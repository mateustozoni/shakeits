# ShakeITS

**Verificação de contratos para TypeScript e JavaScript.** Escreva o que
cada função exige de quem a chama e o que ela deve devolver. O ShakeITS
transforma essas afirmações em obrigações de prova e usa o Z3 para
demonstrá-las ou encontrar um contraexemplo.

> [!WARNING]
> **Prévia de pesquisa (research preview).** Há limitações conhecidas que
> podem levar a provas incorretas. A sintaxe e as APIs ainda podem mudar.
> Consulte os [limites](#limites) e as [hipóteses do modelo](docs/DESIGN.md)
> antes de confiar em um resultado.

[Read in English](README.md) · [Última versão](https://github.com/mateustozoni/shakeits/releases/latest) · [Histórico](CHANGELOG.md)

## Experimente

```sh
npx --yes @gadoscript/shakeits init shakeits-demo
npx --yes @gadoscript/shakeits check shakeits-demo/hello.sts
```

Na primeira execução, o pacote baixa o CLI, o servidor MCP e o Z3 e confere
a soma SHA-256 do arquivo. Em `hello.sts`, troque
`return low > hi ? hi : low;` por `return low;` e rode o segundo comando
outra vez. O verificador encontra um valor acima do limite superior.

Inspirado no [Rattle](https://github.com/anthropics/rattle), o ShakeITS
ajuda a revisar código escrito por pessoas e agentes. Comece pelo contrato.
A prova só cobre as condições que você escreveu.

```ts
// get.sts
@requires Number.isInteger(index) && index >= 0 && index < xs.length
@ensures result === xs[index]
export function get(xs: readonly number[], index: number): number {
  return xs[index]!; // no runtime check: every caller must prove the index is valid
}
```

```console
$ shakeits check get.sts
get.sts
  ✓ get (3 obligations)

3 proved, 0 failed, 0 unknown, 0 functions skipped
```

Se o ShakeITS não conseguir verificar uma função com contrato ou `@verify`,
ele informa o motivo em `skipped`, continua com as demais funções e retorna
código de saída 1. Tanto o JSON da CLI quanto o MCP retornam `ok: false`.
O campo `summary.skipped` conta as funções que ficaram sem verificação.
As funções sem contrato ou `@verify` continuam fora da análise.

Quando o Z3 refuta uma obrigação, você recebe um contraexemplo concreto:

```console
$ shakeits check examples/bugs.sts
  ✗ last (1 obligations)
      ✗ examples/bugs.sts:13: array index is an integer within bounds — counterexample: xs.length = 0
```

## Três formas de escrever um contrato

| Arquivo | Forma do contrato | Válido sem o ShakeITS? |
| --- | --- | --- |
| `.sts` (dialeto do ShakeITS) | linhas `@requires` / `@ensures` acima da função | Não: `shakeits build` gera um `.ts` a partir dele |
| `.ts` | as mesmas tags dentro de um comentário `/** ... */` | Sim, bom para adoção gradual |
| `.js` / `.mjs` | comentário JSDoc, com tipos de `@param {T}` / `@returns {T}` | Sim, roda como está no Node, Bun ou Deno |

```js
/**
 * @param {number[]} xs
 * @param {number} index
 * @returns {number}
 * @requires Number.isInteger(index) && index >= 0 && index < xs.length
 * @ensures result === xs[index]
 */
export function get(xs, index) {
  return xs[index];
}
```

As três formas viram a mesma representação interna e as mesmas provas.

No JSDoc, prefira uma tag por linha. Uma pós-condição também pode aparecer
na mesma linha que uma tag de parâmetro ou retorno. Depois de uma descrição,
escreva `@verify` e predicados de uma palavra em linhas próprias para evitar
que o leitor de JSDoc os interprete como parte do texto.

Também é possível anotar uma função de seta em uma `const` de nível superior,
com expressão ou bloco. Declare cada função separadamente. Veja um exemplo
[em .sts](examples/arrows.sts) e outro [em JavaScript com JSDoc](examples/arrows.js).
Um contrato em uma declaração incompatível gera um erro.

## `@context`: o "porquê", sincronizado com o código

Os contratos dizem *o que* uma função garante. Um bloco `@context` diz *por que*
ela existe e do que depende, para a próxima pessoa ou modelo que mexer nela:

```ts
@context #67e33ddc
Discounts are in percent (0..100), never as a fraction. Checkout calls this
after the coupon was validated, so `percent` is already in range.
@end
@requires price >= 0 && percent >= 0 && percent <= 100
@ensures result >= 0 && result <= price
export function applyDiscount(price: number, percent: number): number { ... }
```

Nos arquivos `.ts` e `.js`, o mesmo bloco vai no comentário de documentação
(`@context` ... `@end`, ou até a próxima tag). Ele funciona em qualquer função,
mesmo fora do subconjunto que o ShakeITS consegue provar.

A etiqueta `#67e33ddc` é uma impressão digital do código e dos contratos da
função (mudanças de espaço em branco não contam). Quando o código muda e o
contexto não, a etiqueta deixa de bater e o contexto fica **desatualizado**
(*stale*):

```console
$ shakeits check examples/context.sts
  ✓ applyDiscount (2 obligations)
      ⚠ examples/context.sts:4: @context is stale (stamped #67e33ddc, code is now #6a0361fd): update it, then `shakeits context --stamp examples/context.sts`
```

| Comando | O que faz |
| --- | --- |
| `shakeits context FILE...` | Lista o `@context` de cada função como faltando, sem etiqueta, atualizado ou desatualizado; sai com código diferente de zero se algum faltar ou estiver desatualizado |
| `shakeits context --prompt FILE...` | Imprime um prompt pronto para enviar, por função faltando ou desatualizada (código, contratos e contexto antigo), pedindo a uma LLM que escreva o novo bloco |
| `shakeits context --stamp FILE...` | Depois que você (ou o agente) revisou o texto, grava a impressão digital atual |
| `shakeits context --fill FILE...` | Escreve cada contexto faltando ou desatualizado com um comando que você configura e depois grava a etiqueta (veja abaixo) |
| `shakeits check --require-context` | Faz um contexto faltando, sem etiqueta ou desatualizado reprovar o build, para CI |

`shakeits build` mantém cada contexto como um comentário `/** @context ... */` no
`.ts` gerado, para que o editor o mostre ao passar o mouse.

### Preenchendo contextos com um modelo

`--fill` não depende de provedor: você indica um comando, o ShakeITS manda o
prompt de uma função na entrada padrão e lê o texto do novo contexto na saída
padrão. Serve qualquer CLI assim (`claude -p`, `llm`, `ollama run ...`, um
script seu).

```toml
# shakeits.toml
[context]
command = "claude -p"   # ou $SHAKEITS_CONTEXT_CMD, ou --command "..."
timeout = 120           # segundos por função
```

```console
$ shakeits context --fill --dry-run src/price.sts   # mostra a diferença, não muda nada
$ shakeits context --fill src/price.sts             # escreve e grava a etiqueta
$ shakeits build --fill-context src/price.sts -o price.ts
```

A linha de comando é dividida em argumentos (aspas e barras invertidas
funcionam) e executada direto, sem shell. O ShakeITS coloca o texto como bloco
`@context ... @end` nativo em `.sts`, ou dentro do comentário `/** */` da função
em `.ts` e `.js`, grava a etiqueta e imprime um resumo com `-`/`+`. Só mexe em
funções com contexto **faltando ou desatualizado**: os atualizados e os
escritos à mão sem etiqueta ficam como estão. Ele recusa (e segue para a
próxima função) quando o comando falha, estoura o tempo, não imprime nada ou
imprime texto que quebraria o comentário (`*/`, uma linha `@end`, uma linha
começando com `@`). Revise a diferença como qualquer outra mudança; o `--fill`
grava a etiqueta no que o modelo escreveu.

Sem comando, `shakeits context --prompt` imprime os prompts para você responder,
e um agente pode usar as ferramentas MCP `shakeits_context_prompt` e
`shakeits_stamp`.

## Strings e objetos

Use `number`, `boolean`, `string`, `void`, arrays e objetos imutáveis.
Declare os campos em um tipo literal, em um `type` ou em uma `interface` do
mesmo arquivo. Campos opcionais e objetos aninhados são aceitos.
Em JavaScript, descreva o objeto no JSDoc, como em
`@param {{x: number, name: string}} p`.

```ts
type Point = { readonly x: number; readonly y: number };

@ensures result.x === p.y && result.y === p.x
export function swap(p: Point): Point {
  return { x: p.y, y: p.x };
}

@requires s.length > 0
@ensures result.length === 1 && s.startsWith(result)
export function firstChar(s: string): string {
  return s[0];
}
```

Strings: literais, template literals, `===`/`!==`, `+`, `< <= > >=`, `.length`,
`s[i]` e `s.charAt(i)` (índice comprovadamente dentro dos limites),
`startsWith`, `endsWith`, `includes`, `indexOf` e, com a semântica do JS
(A17, A27 em DESIGN): `slice` (índices negativos contam do fim) e `substring`
(limita e troca os argumentos), `at(i)` (fora do intervalo é obrigação),
`lastIndexOf`, `repeat(n)` (`n` literal inteiro até 256), `padStart`/`padEnd`
(preenchimento literal), `trim`/`trimStart`/`trimEnd` (conjunto exato de
espaços do ECMAScript), `toUpperCase`/`toLowerCase` só para ASCII
(`@requires isAscii(s)`), `replace`/`replaceAll` (padrão string; sem padrões
`$`) e `String(n)` / `` `${n}` `` para inteiros. `split(sep)` devolve um array
de strings com a semântica do JS (A28 em DESIGN; `.length` e `result[i]`
funcionam; sem `limit`). Expressões regulares são rejeitadas. Em arrays,
`xs.slice(a, b?)` segue a semântica do JS (índices negativos, limitação). Strings são sequências de unidades de código UTF-16, como em
JavaScript (veja A16 em DESIGN).

Objetos não são valores do SMT: cada um é achatado em uma constante do solver
por campo, então `p.x`, `result.x`, literais de objeto (também aninhados) e
`c ? p : q` funcionam, e um objeto pode ser passado e devolvido a outras funções
verificadas. `===` em objetos é igualdade de referência em JS, então é
rejeitado: compare os campos. Atribuir a um campo também é rejeitado: crie um
objeto novo.

## Classes

Os métodos de uma `class` recebem contratos como as funções (também em
`export class`). Dentro de um método de instância, `this.campo` é um parâmetro
de objeto imutável cujos campos são as propriedades declaradas da classe
(`x: number;` em TS, `/** @type {number} */ x;` em JS), ao lado dos parâmetros e
de `result`. Métodos `static` não têm `this`. A função aparece como
`Classe.metodo`.

```ts
@invariant this.lo <= this.hi
export class Range {
  lo: number;
  hi: number;

  @requires lo <= hi
  constructor(lo: number, hi: number) { this.lo = lo; this.hi = hi; }

  @ensures result >= 0
  width(): number { return this.hi - this.lo; }
}
```

Um `@invariant` na classe é assumido na entrada e verificado na saída de todo
método de instância, e verificado no fim do construtor (que só pode declarar
variáveis locais e atribuir cada campo uma vez, `this.f = e;`). Com invariante,
todo método de instância é verificado, mesmo sem contrato. Não há suporte (e é
um erro, nunca um descarte silencioso, quando há contrato) para chamadas entre
métodos, atribuição a campos fora do construtor, `extends`, classes genéricas,
getters/setters e campos privados `#x`. Veja `examples/classes.sts`, `.ts` e
`.js`, `examples/bad_classes.sts` e [DESIGN A29](docs/DESIGN.md).

## Uniões, campos opcionais e arrays

O verificador aceita `T | undefined`, `T | null`, campos opcionais, uniões
de literais de texto ou inteiros e uniões de objetos com uma propriedade
discriminante. Use `if`, `switch`, `typeof` ou `@requires` para restringir os
casos possíveis antes de acessar um campo. Veja [exemplos de uniões](examples/unions.sts).

A igualdade estrita distingue `null` de `undefined`. Um campo ou parâmetro
opcional omitido vale `undefined`, enquanto `T | null` exige um valor
explícito. Em JavaScript, `typeof null === "object"`. Use `x != null` para
excluir os dois casos ou `x ?? d` para escolher um valor padrão.
Em `p?.a.b`, se `p` for `null` ou `undefined`, o resultado é `undefined`.
Se `p` estiver presente, o verificador exige que `a` esteja presente também.
Use `p?.a?.b` para proteger os dois acessos.

Arrays podem conter números, valores booleanos, strings ou objetos imutáveis.
Para editar um array recebido da função chamadora, faça uma cópia com
`xs.slice()`. O verificador permite atribuição dentro dos limites, `push` e
`pop` em arrays locais sem outras referências. Uma anotação de tipo ou
`??` não copia o array. Veja [os exemplos](examples/arrays.sts).

## Laços e quantificadores

Um laço precisa de um `@invariant`: o que é verdade toda vez que a condição do
laço é testada. Em `.sts` ele vai nas linhas logo acima do `while` ou `for`; em
`.ts` e `.js`, em comentários `// @invariant ...` ali. Os contratos podem falar
sobre intervalos inteiros com `forall(lo, hi, k => ...)` e
`exists(lo, hi, k => ...)` (inteiros `lo <= k < hi`) e `implies(a, b)`:

```ts
@requires xs.length > 0
@ensures forall(0, xs.length, k => xs[k] <= result)
@ensures exists(0, xs.length, k => xs[k] === result)
export function max(xs: readonly number[]): number {
  let m = xs[0];
  @invariant Number.isInteger(i) && 1 <= i && i <= xs.length
  @invariant forall(0, i, k => xs[k] <= m)
  @invariant exists(0, i, k => xs[k] === m)
  for (let i = 1; i < xs.length; i++) {
    if (xs[i] > m) {
      m = xs[i];
    }
  }
  return m;
}
```

O ShakeITS verifica que cada invariante vale quando o laço é alcançado e que
mais uma iteração o mantém verdadeiro; depois do laço, ele sabe apenas os
invariantes e que a condição é falsa. Escreva `Number.isInteger(i)` para
contadores: isso permite que o solver raciocine sobre eles como inteiros, o que
é bem mais rápido.

Em `@ensures`, um parâmetro sempre significa o valor que quem chamou passou,
mesmo que o corpo o reatribua.

### Término de laços e recursão

Com `@decreases`, indique uma medida inteira que diminui a cada iteração ou
chamada recursiva. Em recursão mútua, todas as funções do ciclo precisam de
uma medida. Use `shakeits check --require-termination examples/recursion.sts`
para exigir que o verificador também demonstre o término.
Sem essa exigência, uma pós-condição vale se a função retornar.
Veja [os exemplos de recursão](examples/recursion.sts).

## Modo estrito

Uma prova só vale o que o código pressupõe. O TypeScript deixa o código sair do
próprio sistema de tipos, então uma prova pode se apoiar num valor que ninguém
checou. `shakeits check --strict` aponta esses buracos no arquivo inteiro, não
só nas funções com contrato:

| Regra | Marca |
| --- | --- |
| `no-any` | uma anotação de tipo `any` |
| `no-cast` | um cast `as` (exceto `as const`) ou uma asserção `<T>x` |
| `no-non-null` | `!` para dispensar a verificação de inicialização (`items!: string[]`, `let n!: number`) ou afirmar que uma expressão tem valor, exceto diretamente em um índice (`xs[i]!`) |
| `no-ts-ignore` | comentários `@ts-ignore`, `@ts-expect-error` ou `@ts-nocheck` |
| `no-eval` | `eval(...)`, `Function(...)` ou `new Function(...)` |
| `no-declare` | classe, campo, função, variável ou módulo ambiente com `declare` |

```console
$ shakeits check --strict examples/strict.ts
examples/strict.ts
  ✗ examples/strict.ts:3: [no-any] `any` disables type checking: use a precise type, or `unknown` and narrow it
  ✗ examples/strict.ts:9: [no-non-null] non-null `!` is trusted without a check: only `xs[i]!` is allowed, because ShakeITS proves the bounds
  ...
```

Cada achado conta como falha (status de saída 1, `ok: false` em `--json`, e
`strict` lista os achados por arquivo). `xs[i]!` é permitido porque o ShakeITS
prova os limites do próprio `xs[i]`. Para ligar o modo estrito num projeto,
defina `strict = true` em `[check]` no `shakeits.toml`. A ferramenta MCP
`shakeits_check` aceita `"strict": true` para o mesmo resultado.

O que o modo estrito garante: dentro do arquivo verificado, nenhum dos buracos
acima aparece, então os tipos que o ShakeITS lê das anotações são os tipos para
os quais o código foi escrito. O que ele não garante: veja
[DESIGN.md, A15](docs/DESIGN.md). Em especial, módulos importados não são
verificados, e o `tsc` ainda precisa passar.

## O que é verificado

Para toda função com contrato (ou marcada com `@verify`), o ShakeITS prova:

- cada `@ensures` vale em todo `return`, assumindo o `@requires`;
- cada leitura de array `xs[i]` usa um índice inteiro dentro dos limites (em JS,
  uma leitura fora dos limites dá `undefined` em silêncio);
- no modo padrão, não há divisões por zero. Com `--float`, a divisão segue o
  IEEE 754 e pode produzir `Infinity` ou `NaN`
- medidas `@decreases` são não negativas e diminuem a cada passo
- todo `console.assert(...)` vale (como prova, não como checagem em tempo de execução);
- toda chamada a outra função satisfaz o `@requires` dela, e então só o
  `@ensures` dela é assumido sobre o resultado. Os corpos nunca são embutidos,
  então cada função é provada uma vez, isoladamente;
- todo caminho retorna um valor.

## Instalação

Escolha uma. Cada uma coloca `shakeits`, `shakeits-mcp` e (nas duas primeiras)
um [Z3](https://github.com/Z3Prover/z3) incluído, então não há mais nada para
configurar.

```console
$ curl -fsSL https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.sh | sh   # Linux, macOS
$ irm https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.ps1 | iex         # Windows (PowerShell)
$ npm i -g @gadoscript/shakeits                                                             # or: npx @gadoscript/shakeits check file.sts
$ cargo install --git https://github.com/mateustozoni/shakeits shakeits_cli shakeits_mcp    # from source; needs z3 on PATH
```

O script instala em `~/.shakeits/bin` e avisa se isso precisa estar no `PATH`.
Defina `SHAKEITS_VERSION=v0.7.0` para escolher uma versão.

Depois:

```console
$ shakeits doctor            # version, z3 and config; says what is missing
$ shakeits init my-project   # shakeits.toml, hello.sts, AGENTS.md, CLAUDE.md
$ cd my-project && shakeits check hello.sts
$ shakeits update            # later: replace the binary with the latest release
$ shakeits update --version v0.7.0
$ shakeits update --with-tsc # instala também o auxiliar opcional shakeits-tsc (cerca de 10 MB)
```

`shakeits check --typecheck-contracts ARQUIVO` verifica se as expressões de
`@requires`, `@ensures` e `@invariant` são atribuíveis a `boolean`. Usa as
anotações TypeScript ou o JSDoc do JavaScript e indica a linha e a coluna
de cada erro. Defina `typecheck_contracts = true` na seção `[check]` para
ativar a opção na CLI e no editor. Essa checagem experimental requer
`shakeits-tsc` (`SHAKEITS_WITH_TSC=1` na instalação) ou um comando compatível
como `SHAKEITS_TSC=tsc`. Algumas versões podem vir sem o auxiliar. Veja
[como a checagem difere da prova](docs/tsc-rs.md#checking-contracts).

### Verificar com os tipos do projeto TypeScript

Rode o [exemplo de dois arquivos](examples/typed/measure.sts) na raiz do
repositório. O pacote npm baixa o compilador da mesma versão no primeiro
uso explícito de `--typed` ou `--project`. Na instalação nativa, instale o
auxiliar com `shakeits update --with-tsc`.

```sh
npx --yes @gadoscript/shakeits check --typed examples/typed/measure.sts
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json examples/typed/track.sts
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json examples/typed/range.sts examples/typed/cap.sts
```

O compilador resolve o tipo `Readings` importado e infere os tipos de retorno.
O ShakeITS confere os contratos em memória. Em seguida, pede ao Z3 que prove
que o acesso ao array é seguro e que os dois resultados satisfazem seus
contratos. Erros de tipo interrompem a verificação. A opção `--project` ativa
`--typed` com as configurações estritas e os caminhos de importação do projeto.

Sem caminhos de arquivos, o ShakeITS verifica os arquivos TypeScript e
JavaScript com checagem de tipos selecionados pela configuração. Para
limitar a verificação, indique os arquivos na mesma chamada. No último
comando, [cap.sts](examples/typed/cap.sts) importa um tipo de
[range.sts](examples/typed/range.sts). Ambos são processados em memória.

Na seção `[check]` de `shakeits.toml`, use `typed = true` ou
`project = "tsconfig.json"`. A CLI, os comandos do Lean e o editor usam
essas configurações. No MCP, passe `typed` ou `project` como argumento às
ferramentas de verificação e de Lean. Esse modo experimental exige o auxiliar
do ShakeITS. Veja [tipos aceitos, limites e arquivos não salvos](docs/typed-frontend.md).
O exemplo [`points.sts`](examples/typed/points.sts) usa registros importados
e uma união discriminada. Em [`bounds.sts`](examples/typed/bounds.sts), o
compilador infere os tipos de retorno dos métodos de uma classe.
Em [`track.sts`](examples/typed/track.sts), variáveis locais recebem tipos
de outro módulo.

`shakeits build` apaga as linhas de contrato substituindo-as por espaços em
branco, em vez de removê-las, então os números de linha da saída `.ts` batem
com o código `.sts` e nenhum source map é necessário.

Opções de `check`: `--z3 <caminho>` (ou `SHAKEITS_Z3`), `--timeout <segundos>`,
`--json` (saída legível por máquina para ferramentas e agentes),
`--emit-lean <dir>` (veja [Lean 4](#obrigações-difíceis-lean-4)),
`--emit-smt <dir>` para guardar cada obrigação de prova como arquivo SMT-LIB,
`--require-context` e `--strict` (veja [Modo estrito](#modo-estrito)). Elas
também podem ser definidas no `shakeits.toml` (procurado a partir da pasta
atual, subindo):

```toml
[z3]
path = "z3"        # default: $SHAKEITS_Z3, a z3 next to shakeits, then PATH
timeout = 10

[check]
require_context = false
strict = false
```

### Skill para agentes

Para Claude Code e outros agentes que leem as
[Agent Skills](https://agentskills.io), instale a skill no seu projeto:

```console
$ shakeits init --skill        # writes .claude/skills/shakeits/
```

ou copie na mão: `cp -r skills/shakeits <seu projeto>/.claude/skills/` (use
`~/.claude/skills/` para todos os projetos). Ela ensina o ciclo de escrever,
checar e corrigir, a ler contraexemplos e a manter o `@context` atualizado. Rode
`shakeits init --skill` de novo depois de `shakeits update` para atualizá-la. O
`AGENTS.md` deste repositório e o que `shakeits init` cria apontam os agentes
para ela.

## Uso com Claude Code / clientes MCP

`shakeits-mcp` é um servidor Model Context Protocol (stdio) que permite a um
agente verificar, construir e manter o `@context` sem precisar chamar o shell:

Os métodos de instalação acima já o incluem:

```console
$ claude mcp add shakeits -- shakeits-mcp
$ claude mcp add shakeits -- npx -y -p @gadoscript/shakeits shakeits-mcp   # npm, without a global install
```

Outros clientes MCP usam o mesmo comando na configuração JSON:

```json
{
  "mcpServers": {
    "shakeits": { "command": "shakeits-mcp" }
  }
}
```

Ferramentas (cada uma recebe `path`, ou `source` mais `lang` com `sts`, `ts` ou
`js`): `shakeits_check` (veredito, linha, descrição e contraexemplo por
obrigação, mais a desatualização do `@context`; opcionais `z3`, `timeout` e
`strict`), `shakeits_build`, `shakeits_context_status`,
`shakeits_context_prompt` e `shakeits_stamp` (só `path`; reescreve o arquivo).
Ele usa o Z3 incluído, ou um no `PATH` (ou defina `SHAKEITS_Z3`).

## Editor

O comando `shakeits lsp` inicia o servidor de linguagem. Ele publica
diagnósticos dos contratos, mostra o estado dos blocos `@context` e lê as
opções de `shakeits.toml`. Veja a [configuração do editor](README.md#editor-lsp).

## Obrigações difíceis: Lean 4

Quando o Z3 responde `unknown` ou estoura o tempo limite (aritmética não linear,
quantificadores complicados), a obrigação não precisa ficar em aberto. Exporte-a
como um teorema do Lean 4 e prove-o lá:

```sh
shakeits check --emit-lean lean/ src/mathy.sts   # unproved and refuted obligations
shakeits check --emit-lean lean/ --lean-all ...  # every obligation
```

`lean/` vira um projeto [Lake](https://github.com/leanprover/lean4/tree/master/src/lake)
que depende do [Mathlib](https://github.com/leanprover-community/mathlib4)
(necessário para `ℝ`). Cada obrigação vira `lean/Obligations/<função>_<n>.lean`:
um teorema cujas hipóteses `h1`, `h2`, ... são os fatos assumidos e cujo objetivo
é a afirmação, com prova `sorry`. `number` vira `ℝ`, inteiros viram `ℤ`, arrays
viram `ℤ → ℝ`, e `Number.isInteger(x)` vira `∃ k : ℤ, x = k`. Substitua o `sorry`
por uma prova (feita por uma pessoa ou por um agente: veja
[`skills/shakeits/references/lean.md`](skills/shakeits/references/lean.md)) e
depois rode `lake build`. As obrigações que o Z3 *refutou* também são exportadas,
marcadas no comentário de documentação: elas são falsas, então corrija o código.
Reexportar mantém as provas cujo enunciado não mudou. Se o enunciado mudou,
a exportação substitui o arquivo. Ao atualizar, use um diretório novo para
migrar provas manuais, sobretudo as que usam decimais e subtração de inteiros.
Algumas dessas expressões agora têm tipos explícitos para preservar o sentido.

A ferramenta MCP `shakeits_check` aceita `lean: true` (e `lean_all: true`) e
devolve os teoremas em `structuredContent.lean`.

### Tentando provas automáticas

Use um projeto Lake **de confiança**. O Lake e o Lean executam código do
projeto. Novas exportações fixam o Lean e o Mathlib em `v4.24.0` e mantêm os
arquivos de configuração existentes. Este exemplo inclui três obrigações
aritméticas já provadas pelo Z3.

```sh
shakeits check --lean-all --emit-lean lean examples/lean.sts
(cd lean && lake update && lake exe cache get)     # prepara o Mathlib uma vez
shakeits lean prove --json lean examples/lean.sts
shakeits lean check --require-lean lean examples/lean.sts
```

O `lean prove` tenta uma sequência fixa de táticas, entre elas `omega`,
`linarith` e `nlinarith`. Só substitui um `sorry` original depois que o Lean
aceita a prova e os axiomas passam pela verificação. Ao repetir, confere
as provas automáticas de novo. Preserva as provas manuais para o `lean check`,
ignora arquivos ausentes e recusa obrigações marcadas como `REFUTED`.
Sem Lake, não grava provas. O código de saída é 1 se uma tentativa falhar,
uma entrada for rejeitada ou nenhuma prova automática passar. As provas
bem-sucedidas ficam salvas mesmo que outras falhem. O JSON informa o total
gravado em `summary.generated`. Pelo MCP, use `shakeits_lean_prove` com `dir`
e `path` ou `source` após salvar a exportação em disco.

No seu projeto, omita `--lean-all` para tratar as obrigações pendentes.
Rode `shakeits check --lean-proofs lean ARQUIVO` para o resultado completo.

### Conferindo as provas de volta

```sh
shakeits lean check lean/ src/mathy.sts          # relatório por obrigação
shakeits lean check --require-lean --json lean/ src/mathy.sts
shakeits check --lean-proofs lean/ src/mathy.sts # obrigações provadas no Lean contam como provadas
```

Passe os mesmos arquivos de onde exportou. Para cada obrigação, o `lean check`
regera o teorema e exige que `Obligations/<nome>.lean` enuncie exatamente isso,
rejeita `sorry`, `admit`, `axiom`, `native_decide` e afins e, se houver `lake`
no `PATH`, roda o Lean no arquivo, confere o tipo da declaração e os axiomas (`propext`,
`Classical.choice`, `Quot.sound`). Sem `lake` só valem as checagens textuais e
nada conta como provado. Com `--lean-proofs`, uma obrigação que o Z3 deixou
`unknown` passa a provada se a prova Lean passar; as refutadas nunca são
sobrescritas. A ferramenta MCP `shakeits_lean_check` faz a mesma conferência.

A [exportação de strings](examples/lean_strings.sts) usa uma lista de
unidades UTF-16. Assim, o índice de um emoji ou de um substituto isolado
coincide com o do JavaScript. Há suporte para concatenação, tamanho,
indexação, trechos e busca da primeira ocorrência. Operações ainda sem
tradução impedem a exportação da obrigação.

A correção da tradução de SMT para Lean continua sendo uma hipótese do modelo.

## Como funciona

```
.sts / .ts / .js ──oxc parser──▶ AST ──lower──▶ ShakeITS IR ──symbolic execution──▶ obligations ──▶ Z3
                   (contracts                     (owned,                           (SMT-LIB 2)
                    pulled out first)              tiny subset)
```

| Crate | Papel |
| --- | --- |
| [`shakeits_syntax`](crates/shakeits_syntax) | Lê os contratos (sintaxe nativa e comentários de documentação), analisa TS/JS com o [oxc](https://oxc.rs) e rebaixa o subconjunto suportado para a IR |
| [`shakeits_verify`](crates/shakeits_verify) | Execução simbólica da IR em obrigações de prova, e o executor do Z3 |
| [`shakeits_cli`](crates/shakeits_cli) | O comando `shakeits` |
| [`shakeits_mcp`](crates/shakeits_mcp) | O servidor `shakeits-mcp`: as mesmas verificações como ferramentas [MCP](https://modelcontextprotocol.io) |

## Limites

Ao revisar uma prova, leve em conta as hipóteses a seguir.

- **Por padrão, `number` é um real matemático.** Use `shakeits check --float`
  para considerar o arredondamento IEEE 754, `NaN`, `Infinity` e `-0`.
  Nesse modo, `1 / (0 * -1)` dá `-Infinity` e somar 1 a 2^53 não altera
  o valor. Para usar inteiros exatos em índices e contadores, o verificador
  exige que somas e diferenças simbólicas fiquem entre −2^53 e 2^53 e que
  as atribuições preservem essa representação, inclusive o sinal do zero.
  Essas condições podem rejeitar programas corretos. A medida de término
  precisa ser um inteiro finito e diminuir após o arredondamento.
- O subconjunto de tipos exclui herança, genéricos, uniões como `number | string`,
  arrays aninhados e comparação de objetos ou arrays por identidade. Um tipo
  declarado não pode incluir `null` e `undefined` juntos, inclusive por meio de
  um campo ou parâmetro opcional como `x?: T | null`.
- `split` aceita separadores de texto. Expressões regulares, limite de partes,
  conversão de caixa fora de ASCII e `repeat` com contagem simbólica
  estão fora do subconjunto.
- Os laços aceitos são `while` e `for (init; condição; atualização)`.
  `break` e `continue` funcionam sem rótulos. O operador `%` requer inteiros.
  A mutação de parâmetros ou campos de objetos é rejeitada.
- Em `.sts`, comece cada anotação em uma linha própria. A
  [análise com oxc](docs/DESIGN.md) acompanha expressões de várias linhas
  e ignora anotações aparentes em strings, templates e comentários.
  O `build` rejeita anotações inválidas ou fora de lugar.
- Rode também o TypeScript do projeto. A opção `--typecheck-contracts` checa
  os predicados isoladamente. Para imports, use o [modo com os tipos do projeto](#verificar-com-os-tipos-do-projeto-typescript).
- Uma função marcada para verificação que acaba ignorada faz o comando falhar.
  Funções auxiliares que recebem ou retornam objetos ou arrays também precisam
  ser verificadas.
- Para exigir o término, use `--require-termination`.

## Roteiro

1. Avançar na [integração com o compilador](docs/typed-frontend.md). Ele
   resolve imports, assinaturas de funções, membros de classes, variáveis
   locais e [referências a constantes do módulo](examples/typed/fees.sts).
   Os corpos das funções analisados pelo compilador já geram as instruções
   da prova. Uma segunda tradução confere se o resultado coincide com o
   do analisador padrão. Os [próximos passos](docs/tsc-rs.md) incluem verificar chamadas
   entre arquivos e melhorar o desempenho no editor.
2. ~~Modo estrito que rejeita `any`, casts e outros buracos nos tipos do TypeScript.~~
   Feito: veja [Modo estrito](#modo-estrito).
3. ~~Strings, objetos, registros imutáveis e números IEEE 754.~~ Veja
   [Strings e objetos](#strings-e-objetos) e a opção `--float` em [Limites](#limites).
4. ~~Back end em Lean 4 para obrigações que o Z3 não resolve.~~ A
   [CLI e o MCP](#obrigações-difíceis-lean-4) exportam e conferem provas e
   tentam táticas aritméticas. Casos mais difíceis ainda exigem provas manuais.
5. ~~Agent Skills e um servidor MCP para que o Claude possa escrever e corrigir
   provas.~~ Feito: a skill está em [`skills/shakeits`](skills/shakeits) e o
   servidor em [`crates/shakeits_mcp`](crates/shakeits_mcp). Os blocos `@context`
   desatualizados podem ser preenchidos por um comando configurável: veja
   [Preenchendo contextos com um modelo](#preenchendo-contextos-com-um-modelo).
6. ~~Pacote `npm` com binários pré-compilados.~~ Feito: veja [Instalação](#instalação).

Veja [docs/DESIGN.md](docs/DESIGN.md) para o raciocínio e as questões em aberto.

## Trabalhos relacionados

- [Rattle](https://github.com/anthropics/rattle): a inspiração; verifica uma
  linguagem parecida com Rust até os bytes x86.
- [LemmaScript](https://github.com/midspiral/LemmaScript): traduz TypeScript
  anotado para Dafny ou Lean.
- [Dafny](https://dafny.org), [Verus](https://github.com/verus-lang/verus),
  [Prusti](https://github.com/viperproject/prusti-dev): verificadores baseados em
  contratos para outras linguagens.

## Projetos upstream

[Rattle](https://github.com/anthropics/rattle) e
[tsc-rs](https://github.com/pingdotgg/ts-rust) são acompanhados como submódulos
git fixados em `third_party/`, então trocar para uma nova versão upstream, ou
voltar a uma antiga, é um comando só: `scripts/upstream.sh use tsc-rs v0.8.0`.
Eles são opcionais e não são necessários para compilar. Veja
[third_party/README.md](third_party/README.md).

## Licença

[Apache License 2.0](LICENSE), a mesma licença do Rattle e do TypeScript. Veja
[CONTRIBUTING.md](CONTRIBUTING.md).
