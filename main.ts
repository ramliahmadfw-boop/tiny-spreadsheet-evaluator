const fs=require('fs'),zlib=require('zlib');
eval(String(zlib.brotliDecompressSync(fs.readFileSync(__dirname+'/engine.br'))));
