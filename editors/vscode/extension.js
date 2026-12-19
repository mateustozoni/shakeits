// Minimal VS Code client for `shakeits lsp`. Unpublished skeleton: see README.md.
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

function activate(context) {
  const cfg = vscode.workspace.getConfiguration("shakeits");
  const command = cfg.get("path", "shakeits");
  client = new LanguageClient(
    "shakeits",
    "ShakeITS",
    { command, args: ["lsp"] },
    {
      documentSelector: [
        { scheme: "file", language: "shakeits" },
        { scheme: "file", language: "typescript" },
        { scheme: "file", language: "javascript" },
      ],
      initializationOptions: {
        debounceMs: cfg.get("debounceMs", 400),
        checkOnChange: cfg.get("checkOnChange", true),
        codeLens: cfg.get("codeLens", true),
      },
    },
  );
  client.start();

  // The LSP cannot copy to the clipboard; this command asks the server for the
  // prompt text and does it here.
  context.subscriptions.push(
    vscode.commands.registerCommand("shakeits.copyContextPrompt", async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor) return;
      const text = await client.sendRequest("workspace/executeCommand", {
        command: "shakeits.contextPrompt",
        arguments: [editor.document.uri.toString()],
      });
      await vscode.env.clipboard.writeText(text);
      vscode.window.showInformationMessage("ShakeITS: @context prompt copied.");
    }),
  );
}

function deactivate() {
  return client && client.stop();
}

module.exports = { activate, deactivate };
