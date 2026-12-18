"""Usa las 129 palabras del original con el verificador de pendiente estricta."""
import argparse
from pathlib import Path
from hashlib import sha256


def transformar(origen):
    datos = origen.read_bytes()
    if sha256(datos).hexdigest() != "13ffd0c6367f3ca8e98c2cd94962a44ef626a65fd02e352616960f1f67cbb123":
        raise ValueError("El archivo de rutas no coincide con Victus2")
    texto = datos.decode("utf8")
    texto = texto.replace("import Rutas", "import Flexibles")
    texto = texto.replace("namespace Auditoria.Rutas", "namespace Auditoria.Flexibles\nopen Rutas")
    texto = texto.replace("end Auditoria.Rutas", "end Auditoria.Flexibles")
    texto = texto.replace("Ley C", "LeyAlta C").replace("cert hc", "certificado hc")
    texto = texto.replace("transporte_19", "transporte_flexible")
    texto = texto.replace("control/tablas.py", "tablas_flexibles.py desde Victus2")
    if texto.count("certificado hc") != 129:
        raise ValueError("Número de rutas inesperado")
    return texto


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("origen", type=Path)
    argumentos.add_argument("destino", type=Path)
    opciones = argumentos.parse_args()
    with opciones.destino.open("x", encoding="utf8") as salida:
        salida.write(transformar(opciones.origen))
