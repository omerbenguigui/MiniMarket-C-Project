# MiniMarket Studio

Run **MiniMarketStudio.exe** from the extracted Windows x64 package. If your browser stays closed, copy the local URL printed in the terminal into your browser. Keep that URL private. Sign out and close the terminal when finished.

## First session

1. Register a local username and a password of 10–256 characters. Choose the sample business for practice or create an empty one for your records.
2. Open Checkout and type a product code or use a scanner configured to send Enter. Try 1001 in the sample. Check the receipt and the resulting ledger entries. Refund items through the receipt to keep stock and revenue consistent.
3. Use a separate business for each independent ledger. Branches share a business. Register teammates locally first. An owner can grant Accountant access for finance or Employee access for store operations. Review activity in the audit log.
4. Both Studio programs share the same local SQLite file at ~/BusinessStudio/business.sqlite. Refresh the other window before editing. Close both apps before copying the entire BusinessStudio directory for an offline backup.

## Two windows, one business

Either Studio executable works on its own. Each includes checkout, inventory and finance. MiniMarket starts owners at Checkout and Budget Manager opens Overview. They share data only when using the same local database and business. A matching business name alone does not link separate records.

1. In MiniMarket, create a sample store once. Open Budget Manager under the same operating system account. Sign into the existing local account and select that store.
2. Sell an item in MiniMarket. Budget Manager checks for a new local version every five seconds while visible and when it regains focus. This check does not extend the 30-minute idle timeout.
3. Select **Review changes**. A stale form cannot overwrite a newer version. Copy any unsaved details before refreshing and re-enter them if needed.
4. In **Ledger & debts**, select the receipt reference on the sale or cost row. The details include related refunds across months. Cash flow tracks the payment less refunds. Gross profit also deducts the cost of goods still sold. Owners and accountants can review this breakdown.

For separate records, create a different business. The change alert only checks this computer. It never uploads to the cloud.

## Moving to another computer

- On the source computer, open Cloud as the owner. Create a separate email account for the vault with a unique password of at least 12 characters. Confirm the email and return to Studio to sign in.
- Choose one slot per business (1–20). Upload manually with a separate encryption passphrase of at least 12 characters. Save the slot and passphrase in a password manager. A lost passphrase cannot be recovered.
- On the destination, register locally first. Open Cloud restore, sign into the same cloud account and enter the same slot and passphrase. Restore creates a new business copy. Check balances before continuing. Assign local access again.
- Upload after editing. A newer remote version can block an outdated upload. Restore a fresh copy and reconcile any local changes manually. There is no automatic merge or continuous sync. Keep independent backups. Photos count toward the snapshot size limit.

## Security and scope

The local database is unencrypted. Protect the operating system account and disk. App roles do not protect against someone with filesystem access. The cloud stores encrypted business snapshots (AES-GCM with a PBKDF2-derived key), account identity and slot metadata. Local login credentials and permissions stay on the device. The bundled Supabase endpoint uses a publishable key with row-level security. For independent hosting, apply cloud.sql in a new project and change the endpoint and public key in cloud.py. Never ship a service key.

Use sample data for evaluation. Payment types record transactions only. Receipts, payroll and projections are illustrative and require review before business use. The classic C simulation and saves remain independent.

## Build from the repository root

The classic Visual Studio solution builds the C console. Studio adds a C11 calculation library, a Python local server and a browser interface. On Windows use an x64 Native Tools Command Prompt with Python 3.12.

```bat
python -m pip install "cryptography>=46,<51" "pyinstaller>=6.16,<7"
studio\build.cmd MiniMarket
```

Linux with Python in a virtual environment

```sh
gcc -std=c11 -Wall -Wextra -shared -fPIC studio/core.c -o studio/retail.so
python -m pip install 'cryptography>=46,<51'
python studio/test_studio.py
python studio/app.py
```
