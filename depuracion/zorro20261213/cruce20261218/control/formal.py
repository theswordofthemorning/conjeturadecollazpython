"""Lee el Git de Banthia sin modificarlo y recompila las pruebas en un temporal.

Se requiere la caché Mathlib de las versiones fijadas en lake-manifest.json.
Se puede compartir la compilación del proyecto externo mediante --cache.
Sin esa opción se crea una nueva con los imports de las dos raíces comprobadas.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import cache
from hashlib import sha1, sha256
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory

REV = "13d5a77337e26bec24e11c0b70c441deddf3a15c"
RAICES = {"Level.Descent.Results": 34, "Level.Count.Audit": 9}
HERRAMIENTA = "leanprover/lean4:v4.35.0-rc2"
OPCIONES = ["-DElab.async=false", "-Dpp.unicode.fun=true", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
            "-Dweak.linter.mathlibStandardSet=true"]
BASE = Path(__file__).resolve().parents[1]
ZORRO = BASE.parent
HISTORIA = [
    (ZORRO.parent/"raton20261212", "Salidas PuenteFases Contraofensiva Copa TresUnos "
     "AutomataCamaleonas LecturaCamaleonas IntervaloCamaleonas TechoCamaleonas"),
    (ZORRO, "Reinicios TresCimas QuinceMenos BasesPadres IdentidadBase Conservacion DosDestinos TresSitios"),
    (ZORRO/"victus_20261218/controles", "Cota"),
    (ZORRO/"victus2_20261218/lean", "Primeros Masas Blancos Frontera Series Rutas Criterio Bloques Aplicar "
     "Flexibles Divergencia Visita PasoNecesario"),
    (ZORRO/"victus3_20261218/lean", "Brecha Precio PrecioLateral FechaImpar CuatroImpares "
     "ReglaImpar SoporteImpar AdelantoImpar RachaInversa DosSitiosSeis BandaImpar IntervaloImpar "
     "RelojSeis UnicaSeis OptimaSeis RedondeoSeis SocioTardio Tardio27")
]
PATRON = re.compile(r"(?m)^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)")
AXIOMAS = {"propext", "Classical.choice", "Quot.sound"}


def git(ruta, *args):
    return subprocess.check_output(["git", "-C", ruta, *args])


def dependencias(texto):
    while "/-" in texto:
        reducido = re.sub(r"/-((?!/-|-/)[\s\S])*?-/", "", texto)
        if texto == reducido:
            break
        texto = reducido
    return set(PATRON.findall(texto))


def ruta(nombre, extension):
    return Path(nombre.replace(".", "/")+extension)


def preparar(repo, salida):
    for nombre in ("NOTICE", "LICENSE"):
        assert git(repo, "show", REV+":"+nombre) == (BASE/"banthia"/nombre).read_bytes()
    assert git(repo, "show", REV+":lean-toolchain").decode().strip() == HERRAMIENTA
    historial = git(repo, "ls-tree", "-r", REV, "CollatzPosDens", "Level")
    blobs = {s.split(b"\t")[1].decode(): s.split()[2].decode() for s in historial.splitlines()}
    archivo = git(repo, "archive", REV, "CollatzPosDens", "Level")
    datos = {}
    with tarfile.open(fileobj=io.BytesIO(archivo)) as t:
        for f in t:
            if f.isfile() and f.name.endswith(".lean"):
                datos[f.name[:-5].replace("/", ".")] = t.extractfile(f).read()
    grafo = {}
    pila = list(RAICES)
    while pila:
        m = pila.pop()
        if m in grafo:
            continue
        nombre = ruta(m, ".lean")
        contenido = datos[m]
        objeto = b"blob %d\0" % len(contenido) + contenido
        assert sha1(objeto).hexdigest() == blobs[nombre.as_posix()]
        fichero = salida/"src"/nombre
        fichero.parent.mkdir(parents=True, exist_ok=True)
        fichero.write_bytes(contenido)
        imports = dependencias(contenido.decode())
        assert not {"Challenge", "Solution"} & imports
        grafo[m] = imports & datos.keys()
        pila.extend(grafo[m])
    assert len(grafo) == 3020
    for raiz, cantidad in zip(RAICES, (1596, 2799)):
        pila = [raiz]
        vistos = set()
        while pila:
            m = pila.pop()
            if m not in vistos:
                vistos.add(m)
                pila.extend(grafo[m])
        assert len(vistos) == cantidad
    print("Módulos combinados", len(grafo), flush=True)
    with (salida/"grafo.json").open("w") as f:
        json.dump({m: sorted(s) for m,s in grafo.items()}, f, sort_keys=True)
    with (salida/"fuentes.sha256").open("w") as f:
        for m in sorted(grafo):
            print(sha256(datos[m]).hexdigest(), ruta(m, ".lean"), sep="  ", file=f)
    return grafo


def librerias(repo, paquetes, biblioteca):
    if biblioteca:
        assert (biblioteca/"Mathlib").is_dir()
        return str(biblioteca)
    carpeta = paquetes or repo/".lake/packages"
    lista = []
    for p in json.loads(git(repo, "show", REV+":lake-manifest.json"))["packages"]:
        local = carpeta/p["name"]
        assert git(local, "rev-parse", "HEAD").decode().strip() == p["rev"]
        lista.append(str(local/".lake/build/lib/lean"))
    return os.pathsep.join(lista)


def ejecutar(nombre, archivo, origen, registro, opciones, objeto=None):
    comando = [os.environ["LEAN_EJECUTABLE"], "-j1"] + opciones
    if objeto is not None:
        objeto.parent.mkdir(parents=True, exist_ok=True)
        comando.extend(["-o", objeto])
    with registro.open("w") as f:
        p = subprocess.run([*comando, archivo], cwd=origen, stdout=f, stderr=subprocess.STDOUT)
    texto = registro.read_text()
    if p.returncode or re.search(r"sorryAx|uses .sorry.|error:|ofReduceBool|ofReduceNat", texto):
        raise RuntimeError(f"Error en {nombre}\n{texto[-3500:]}")
    return texto


def compilar(grafo, salida, carpeta, trabajos, biblioteca):
    os.environ["LEAN_PATH"] = os.pathsep.join((str(carpeta), biblioteca))
    restantes = set(grafo)
    hechos = set()
    tareas = {}
    hijos = {m: set() for m in grafo}
    for m, lista in grafo.items():
        for x in lista:
            hijos[x].add(m)

    @cache
    def altura(m):
        return 1+max((altura(x) for x in hijos[m]), default=0)

    with ThreadPoolExecutor(trabajos) as grupo:
        while tareas or restantes:
            listos = sorted((m for m in restantes if grafo[m] <= hechos),
                            key=lambda m: (-altura(m), -len(hijos[m]), m))
            for m in listos[:trabajos-len(tareas)]:
                restantes.remove(m)
                futuro = grupo.submit(ejecutar, m, ruta(m, ".lean"), salida/"src",
                                      salida/"log"/(m+".txt"), OPCIONES, carpeta/ruta(m, ".olean"))
                tareas[futuro] = m
            if not tareas:
                raise RuntimeError("Importaciones circulares")
            for resultado in wait(tareas, return_when=FIRST_COMPLETED)[0]:
                resultado.result()
                hechos.add(tareas.pop(resultado))
                if len(hechos)%50 == 0 or len(hechos) == len(grafo):
                    print("Externos", len(hechos), "/", len(grafo), flush=True)


def extraer(texto, origen):
    lineas = []
    for linea in texto.splitlines():
        if " depends on axioms:" in linea:
            m = re.fullmatch(r"'(.+)' depends on axioms: \[(.+)\]", linea)
            assert m and set(m[2].split(", ")) <= AXIOMAS, (origen, linea)
            lineas.append(linea)
        elif linea.endswith("does not depend on any axioms"):
            lineas.append(linea)
    return lineas


def filas_anteriores(salida):
    v3 = ZORRO/"victus3_20261218"
    orden = salida/"orden.txt"
    archivo = salida/"Filas27.lean"
    lista = [int(l.split()[0]) for l in (ZORRO/"padres_tres_20261215.txt").read_text().splitlines()]
    lista.sort(key=lambda r: (r%36, format(r//36, "014b")[::-1]))
    orden.write_text(" ".join(map(str, lista))+"\n")
    subprocess.run(["python3", "-B", "-I", v3/"control/filas27.py", "--orden", orden,
                    "--tabla", v3/"evidencia/prefijos27.csv", "--destino", archivo,
                    "--bloque", "125"], check=True)
    huella = (BASE/"evidencia/filas27.sha256").read_text().split()[0]
    assert sha256(archivo.read_bytes()).hexdigest() == huella
    return archivo


def reloj(salida):
    exe = salida/"reloj_inverso"
    tabla = BASE/"evidencia/poligonos.csv"
    grafo = salida/"flex.txt"
    subprocess.run(["g++", "-std=c++17", "-O3", BASE/"control/reloj_inverso.cpp",
                    "-o", exe], check=True)
    with grafo.open("w") as f:
        subprocess.run([exe, tabla, "464", "10", "417314", "500000000000", "8", "500"],
                       stdout=f, check=True)
    subprocess.run(["python3", "-B", "-I", BASE/"control/saltos.py", "--tabla", tabla,
                    "--grafo", grafo, "--destino", salida], check=True)
    huellas = {fila.split()[1]: fila.split()[0] for fila in
               (BASE/"evidencia/saltos.sha256").read_text().splitlines()}
    assert set(huellas) == {"flex.txt", "Poligonos.lean", "Saltos.lean"}
    for nombre, huella in huellas.items():
        assert sha256((salida/nombre).read_bytes()).hexdigest() == huella
    return {n: salida/(n+".lean") for n in ("Poligonos", "Saltos")}


def camaleonas(salida):
    """Extrae literalmente los enunciados y pruebas de los que depende el lector.

    Se reemplaza la cadena de imports de las tablas antiguas por los imports
    mínimos. Se conservan enteros el autómata, su optimalidad y su techo.
    """
    raton = ZORRO.parent/"raton20261212"

    def parte(nombre, inicio, fin):
        original = (raton/(nombre+".lean")).read_text()
        return original[original.index(inicio):original.index(fin)].strip()+"\n"

    base = (
        "import TresUnos\nnamespace CambiosFantasma\nopen Salidas PuenteFases\n" +
        parte("CambiosFantasma", "def Sigue", "theorem bloque") +
        parte("PrecioFantasma", "structure Tramo", "def cambios") +
        "end CambiosFantasma\n" +
        parte("CuentaCamaleonas", "namespace Camaleonas", "def cuenta") +
        parte("RealizarCamaleonas", "def Progresion", "theorem anteponer") +
        "end Camaleonas\n"
    )
    resultado = {"RealizarCamaleonas": salida/"RealizarCamaleonas.lean"}
    resultado["RealizarCamaleonas"].write_text(base)
    for nombre, antes, ahora in [
        ("FrecuenciaSesentaTres", "FrecuenciaRama", "TresUnos"),
        ("CriterioCamaleonas", "EspectroCamaleonas", "TechoCamaleonas"),
    ]:
        original = (raton/(nombre+".lean")).read_text()
        assert original.count("import "+antes) == 1
        resultado[nombre] = salida/(nombre+".lean")
        resultado[nombre].write_text(original.replace("import "+antes, "import "+ahora))
    return resultado


LOCALES = ["-s", "131072", "-DautoImplicit=false"]


def fuentes_locales(salida):
    lista = {}
    for directorio, nombres in HISTORIA:
        lista.update({n: directorio/(n+".lean") for n in nombres.split()})
    victus2 = ZORRO/"victus2_20261218"
    tablas = salida/"Tablas.lean"
    subprocess.run(["python3", "-B", "-I", victus2/"control/tablas.py",
                    "--salida", tablas], check=True)
    huellas = {fila.split()[1]: fila.split()[0] for fila in
               (victus2/"evidencia/generados.sha256").read_text().splitlines()}
    assert sha256(tablas.read_bytes()).hexdigest() == huellas[tablas.name]
    lista["Tablas"] = tablas
    palabras = salida/"Palabras.lean"
    # Victus 2 exige un destino nuevo, también al reanudar una compilación.
    with TemporaryDirectory(dir=salida) as carpeta:
        nueva = Path(carpeta)/palabras.name
        subprocess.run(["python3", "-B", "-I", victus2/"control/tablas_flexibles.py",
                        tablas, nueva], check=True)
        assert huella(nueva) == huellas[palabras.name]
        nueva.replace(palabras)
    lista["Palabras"] = palabras
    lista["Filas27"] = filas_anteriores(salida)
    lista.update(reloj(salida))
    lista.update(camaleonas(salida))
    rapidos = salida/"ValoresRapidos.lean"
    control = subprocess.check_output(["python3", "-B", "-I", BASE/"control/pesos_rapidos.py",
                                       "--pasos", "50", "--salida", rapidos])
    assert control == (BASE/"evidencia/pesos_rapidos.txt").read_bytes()
    lista["ValoresRapidos"] = rapidos
    balance = salida/"BalanceFases.lean"
    control = subprocess.check_output(["python3", "-B", "-I", BASE/"control/balance_fases.py",
                                       "--salida", balance])
    assert control == (BASE/"evidencia/balance_fases.txt").read_bytes()
    lista["BalanceFases"] = balance
    for fichero in sorted((BASE/"lean").glob("*.lean")):
        assert fichero.stem not in lista
        lista[fichero.stem] = fichero
    lista["LeerPruebas"] = BASE/"control/LeerPruebas.lean"
    return lista


def huella(archivo):
    return sha256(archivo.read_bytes()).hexdigest()


def orden_local(lista, version, salida):
    """Una clave incluye fuente y predecesores, incluso después de una pausa."""
    comunes = [version, HERRAMIENTA, REV, OPCIONES, LOCALES, huella(salida/"fuentes.sha256")]
    directos = {n: dependencias(f.read_text()) for n, f in lista.items()}
    pendientes = {n: ds & lista.keys() for n, ds in directos.items()}
    claves = {}
    while pendientes:
        nombre = next((n for n in pendientes if pendientes[n] <= claves.keys()), None)
        if nombre is None:
            raise RuntimeError("Dependencia circular local")
        padres = {d: claves[d] for d in sorted(pendientes.pop(nombre))}
        datos = [comunes, nombre, huella(lista[nombre]), padres]
        clave = sha256(json.dumps(datos, ensure_ascii=False).encode()).hexdigest()
        claves[nombre] = clave
        yield nombre, clave, directos[nombre]


def validar_local(nombre, fuente, texto):
    revisadas = extraer(texto, nombre)
    if fuente.parent == BASE/"lean" or nombre in ("Poligonos", "Saltos"):
        if not revisadas or len(revisadas) != fuente.read_text().count("#print axioms"):
            raise RuntimeError(f"Falta la revisión de axiomas de {nombre}")
    return revisadas


def verificar_local(nombre, fuente, clave, aqui, registro):
    """Sólo se recuperan objetos de una ejecución local de confianza del mismo árbol."""
    objeto = aqui/(nombre+".olean")
    salida = registro/(nombre+".log")
    marca = registro/(nombre+".json")
    destino = aqui/fuente.name
    archivos = (destino, objeto, salida)
    if marca.exists() and nombre != "LeerPruebas" and all(a.exists() for a in archivos):
        control = json.loads(marca.read_text())
        if control == [clave, *map(huella, archivos)] and huella(destino) == huella(fuente):
            return validar_local(nombre, fuente, salida.read_text())
    marca.unlink(missing_ok=True)
    shutil.copyfile(fuente, destino)
    texto = ejecutar(nombre, fuente.name, aqui, salida, LOCALES, objeto)
    revisadas = validar_local(nombre, fuente, texto)
    marca.write_text(json.dumps([clave, *map(huella, archivos)])+"\n")
    return revisadas


def locales(salida, carpeta, biblioteca, version):
    aqui = salida/"local"
    aqui.mkdir(exist_ok=True)
    registro = salida/"log"
    os.environ["LEAN_PATH"] = os.pathsep.join((str(aqui), str(carpeta), biblioteca))
    comprobadas = []
    for raiz, cantidad in RAICES.items():
        externos = ejecutar(raiz, ruta(raiz, ".lean"), salida/"src",
                            registro/(raiz+".log"), OPCIONES)
        lineas = extraer(externos, raiz)
        assert len(lineas) == cantidad
        comprobadas.extend(lineas)
    lista = fuentes_locales(salida)
    with (salida/"axiomas.txt").open("w") as f:
        print(version, REV, *comprobadas, sep="\n", file=f, flush=True)
        for i, (nombre, clave, _) in enumerate(orden_local(lista, version, salida), 1):
            print("Local", i, "/", len(lista), nombre, flush=True)
            revisadas = verificar_local(nombre, lista[nombre], clave, aqui, registro)
            if revisadas:
                print(nombre, *revisadas, sep="\n", file=f, flush=True)
    for nombre, muestra in (("Minimos", "minimos.csv"), ("PagosPrueba", "eval_pagos.csv")):
        archivo = nombre+".lean"
        shutil.copyfile(BASE/"control"/archivo, aqui/archivo)
        ejecutar(nombre, archivo, aqui, salida/muestra, LOCALES)
        if (salida/muestra).read_bytes() != (BASE/"evidencia"/muestra).read_bytes():
            raise RuntimeError("La lectura de Lean difiere en " + muestra)
    subprocess.run(["python3", "-B", "-I", BASE/"control/dependencias.py", "--terminos",
                    aqui/"pruebas.tsv", "--destino", salida], check=True)


def principal(op):
    os.environ["ELAN_TOOLCHAIN"] = HERRAMIENTA
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ.setdefault("MIMALLOC_PURGE_DELAY", "0")
    os.environ.setdefault("MALLOC_ARENA_MAX", "2")
    os.environ["LEAN_EJECUTABLE"] = subprocess.check_output(["elan", "which", "lean"]).decode().strip()
    version = subprocess.check_output(["lean", "--version"]).decode().strip()
    assert "4.35.0-rc2" in version
    print(version, flush=True)
    assert op.trabajos >= 1
    op.salida.mkdir(parents=True, exist_ok=True)
    if op.reanudar_locales and not op.cache:
        raise ValueError("--reanudar-locales requiere --cache de la misma compilación externa")
    (op.salida/"log").mkdir(exist_ok=op.reanudar_locales)
    grafo = preparar(op.repo, op.salida)
    if op.solo_fuentes:
        return
    biblioteca = librerias(op.repo, op.paquetes, op.biblioteca)
    carpeta = op.cache or op.salida/"compiled"
    if not op.cache:
        compilar(grafo, op.salida, carpeta, op.trabajos, biblioteca)
    for m in grafo:
        assert (carpeta/ruta(m, ".olean")).is_file(), m
    locales(op.salida, carpeta, biblioteca, version)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--salida", required=True, type=Path)
    p.add_argument("--cache", type=Path, help="Directorio de .olean de la revisión exacta")
    p.add_argument("--trabajos", default=2, type=int)
    p.add_argument("--reanudar-locales", action="store_true", help="Reutilizar sólo una salida propia y de confianza")
    p.add_argument("--solo-fuentes", action="store_true")
    grupo = p.add_mutually_exclusive_group()
    grupo.add_argument("--paquetes", type=Path, help="Directorio .lake/packages ya compilado")
    grupo.add_argument("--biblioteca", type=Path, help="Bibliotecas ya reunidas, sin el proyecto")
    op = p.parse_args()
    for campo, valor in vars(op).items():
        if isinstance(valor, Path):
            setattr(op, campo, valor.resolve())
    principal(op)
