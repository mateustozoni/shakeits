# ShakeITS

**Contratos verificados por máquina para TypeScript e JavaScript, com núcleo em Rust.**

O ShakeITS leva a ideia do [Rattle](https://github.com/anthropics/rattle), da
Anthropic, para o TypeScript: cada função traz um contrato (`@requires` /
`@ensures`), uma pessoa revisa o contrato e a máquina prova que o código o
cumpre. O alvo é código escrito por agentes de IA, em que ler cada linha não é
realista, mas ler os contratos é.

> **Estado: v0, experimental.** Prova funções pequenas e puras com `number`,
> `boolean` e `number[]`. Os limites e as suposições estão no
> [README em inglês](README.md#limits) e em [docs/DESIGN.md](docs/DESIGN.md).

```ts
// get.sts
@requires Number.isInteger(index) && index >= 0 && index < xs.length
@ensures result === xs[index]
export function get(xs: readonly number[], index: number): number {
  return xs[index]!; // sem checagem em tempo de execução: quem chama precisa provar
}
```

```console
$ shakeits check get.sts
get.sts
  ✓ get (3 obligations)
```

## Três formas de escrever contratos

| Arquivo | Forma do contrato | Válido sem o ShakeITS? |
| --- | --- | --- |
| `.sts` (dialeto ShakeITS) | linhas `@requires` / `@ensures` acima da função | Não: `shakeits build` gera o `.ts` |
| `.ts` | as mesmas tags dentro de um comentário `/** ... */` | Sim, bom para adotar aos poucos |
| `.js` / `.mjs` | comentário JSDoc, tipos via `@param {T}` / `@returns {T}` | Sim, roda direto em Node, Bun ou Deno |

## `@context`: o "porquê", sempre atualizado

Além dos contratos, um bloco `@context` ... `@end` explica por que a função
existe e do que ela depende, para a próxima pessoa ou modelo que mexer nela.
Ele leva um carimbo (`@context #67e33ddc`) com a impressão digital do código e
dos contratos. Se o código muda e o contexto não, o `shakeits check` avisa
que o contexto está desatualizado.

```console
$ shakeits context arquivo.sts            # lista: faltando, sem carimbo, ok, desatualizado
$ shakeits context --prompt arquivo.sts   # gera o prompt para a LLM reescrever o contexto
$ shakeits context --stamp arquivo.sts    # depois de revisar, grava o carimbo novo
$ shakeits check --require-context ...    # no CI: contexto faltando ou velho quebra o build
```

## Como rodar

Precisa de Rust e do [Z3](https://github.com/Z3Prover/z3) no `PATH`.

```console
$ cargo install --path crates/shakeits_cli
$ shakeits check examples/*.sts examples/*.js
$ shakeits build examples/safe_index.sts -o safe_index.ts
```

## Licença

[Apache 2.0](LICENSE), a mesma do Rattle e do TypeScript.
