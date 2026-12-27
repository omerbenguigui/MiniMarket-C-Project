## Plan deliveries, compare stock policies and track expiry

Version 2.0.1 recognizes UTF-8 byte order marks and comments before the inventory header. Missing headers are rejected to avoid dropping the first product.

[Watch the walkthrough](https://raw.githubusercontent.com/omerbenguigui/MiniMarket-C-Project/main/docs/walkthrough.mp4) · [Transcript](https://github.com/omerbenguigui/MiniMarket-C-Project/blob/main/docs/walkthrough.md)

**Windows x64** — extract the Windows ZIP in a writable folder. Start Demo.cmd for sample data or run MiniMarket.exe for regular use. The standalone executable is identical to the copy in the ZIP. The binaries are unsigned.

**Visual Studio 2022** — extract Source code (zip) and open MiniMarket.sln with Desktop development with C++ installed.

This version reads the original inventory.csv and config.txt inputs. Keep sim_state.bin for use with the previous program. Version 2 uses separate state and journal files.
