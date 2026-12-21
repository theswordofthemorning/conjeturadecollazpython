# Cómo comprobar las tandas

[Cierre verificado](CIERRE.md) · [Axiomas de las dos raíces y del laboratorio](evidencia/axiomas.txt)

[Resultados y alcance](README.md) · [Guion de reproducción](comprobar.sh) · [Evaluador de Lean](control/formal.py)

## Qué se comprueba

* Las pruebas en [lean/](lean/) se compilan con Lean 4.35.0-rc2,
  revisión `11acb17ec6b07a8f9e9173e6845197929540936b` en Linux x86-64.
  Para cada uno de esos archivos se comprueba que se recogieron todas
  sus lecturas `#print axioms`. Los únicos axiomas admitidos son
  `propext`, `Classical.choice` y `Quot.sound`. El control también falla
  ante un error de Lean, `sorryAx`, un aviso de uso de `sorry` o una
  dependencia declarada de `ofReduceBool` o `ofReduceNat`.
* Los [controles externos](control/) trabajan con los parámetros
  indicados en [comprobar.sh](comprobar.sh). Las cuentas enteras, las
  huellas y las muestras prueban cosas distintas. Una coincidencia
  de tablas da un control de reproducción. Las afirmaciones universales
  requieren el argumento de la ficha o el teorema que se identifica en
  ella. Un teorema con premisas sigue exigiendo esas premisas.
* Se distinguen el mapa clásico C, el atajo T y el paso de impar a impar S
  de [esta ficha](CUENTA.md). La órbita sigue después de 1. «Hasta»
  incluye el último instante salvo que se indique un intervalo abierto.
  Los 6800 [restos](../padres_tres_20261215.txt) etiquetan familias
  infinitas y los parámetros empiezan en cero.

## Ejecutar por grupos

En Linux, desde esta carpeta, con Bash, Git, GNU coreutils, Python 3
(se usó 3.12.3), g++ (se usó 13.3.0) con C++17 y OpenMP. Los grupos
`cuenta`, `piloto` y `marcha` usan GMP y su interfaz C++. `GMP_PREFIX`
admite una instalación Debian local con `include` y `lib/<arquitectura>`
y bibliotecas estáticas. Omitirlo para enlazar con las del sistema.
Cada ejecución escribe en un directorio temporal y compara con la
[evidencia](evidencia/) guardada. Para Lean se conserva además la
carpeta indicada en `SALIDA`. Usar rutas absolutas.

```bash
bash comprobar.sh perfiles
bash comprobar.sh trayectorias cortas
bash comprobar.sh salon
```

| Grupo | Objeto del contraste |
| --- | --- |
| `perfiles` | Los seis árboles de Ratón, capital, barreras, letras y pesos por padre |
| `lectores` | Bases y lectura de candidatos en los 128 primeros períodos, tiempos y pagos frente a dos muestras de Lean |
| `trayectorias` | Relojes, parejas, listas, esperas y progresiones |
| `salon` | Fases negativas, separaciones, solapes y piloto de 2472 cifras |
| `cortas` | Restos mixtos, umbrales del retiro finito y tabla de cuatro quintos |
| `codigos` | Datos de Victus3 hasta 13 bits, prefijo PIP y precios por código |
| `fechas` | Filas de 27 sitios, huellas de las 6800 familias y control por bloques |
| `marcas` | Dos cuentas del filtro de 16 y dos de la combinación en 30 |
| `piloto` | Marchas directa e inversa de los dos lados en 128 y 8192 |
| `marcha` | Partiendo de la distribución de 30, seis plazos hasta 8192 y control en sentido contrario |
| `cabeceras` | Bases de las tablas de 241 y 935 y reconstrucciones hacia los cinco destinos |
| `cuenta` | Tabla inversa, polígonos y reproducción del certificado del reloj |
| `tronco` | Pesos de las ramas inversas y cortes con destino variable |
| `formal` | Compilación, axiomas de las declaraciones consultadas, dos evaluaciones y grafo de dependencias |

`fechas`, `marcas`, `piloto` y `marcha` son censos costosos. Ejecutarlos
por separado si se desea reproducirlos. `HILOS` vale 2 por defecto.
El control de `marcha` se sirve de la distribución guardada, cuya
procedencia se comprueba en `marcas`. En ambos sentidos se amplía de
25 a 30 el límite del peso inicial en una copia temporal del código de
Victus3. `lectores` lee los resultados de `Minimos.lean` y
`PagosPrueba.lean` que vuelve a generar `formal`.

## Fuentes de Banthia y Mathlib

Los últimos cuatro grupos necesitan Elan con la versión indicada y
`BAN` apuntando a un repositorio Git que contenga la revisión
`13d5a77337e26bec24e11c0b70c441deddf3a15c` de
[collatz-density-local](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c).
Se lee la revisión con `git archive`, se comparan los objetos con
`git ls-tree` y se coteja el [manifiesto SHA-256](banthia/fuentes.sha256).
No se cambia la copia de trabajo de ese repositorio. Se conservan
el [aviso de atribución](banthia/NOTICE) y la [licencia Apache 2.0](banthia/LICENSE).
Las adaptaciones locales de los argumentos de Banthia se identifican
en las cabeceras de las pruebas y en las fichas de cada mejora.

```bash
export BAN=/ruta/absoluta/collatz-density-local
bash comprobar.sh cuenta
bash comprobar.sh cabeceras tronco
```

`formal` usa los paquetes ya compilados de `$BAN/.lake/packages`
o del directorio `PAQUETES`. Se contrastan los HEAD con el
`lake-manifest.json` de esa revisión, incluido Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. También admite
`BIBLIOTECA` como directorio único que ya reúne las bibliotecas
de esas versiones, sin módulos de los dos proyectos. Esa opción
presupone que ya se verificó su procedencia.

```bash
export SALIDA="$(mktemp -d)"
HILOS=1 bash comprobar.sh formal
```

Conviene reservar varias horas y varios GiB libres al margen de
Mathlib. En una máquina de 15 GiB sin intercambio se alcanzó el
límite de memoria al lanzar varias pruebas grandes a la vez.
Cada proceso Lean trabaja con `-j1`. `HILOS` fija cuántos procesos
externos pueden coexistir. Las pruebas locales se ejecutan en serie.

El cierre de importaciones de `Level.Descent.Results` tiene 1596
módulos y el de `Level.Count.Audit`, 2799. La unión contiene 3020.
Los dos archivos raíz se vuelven a ejecutar para leer 34 y 9 informes
de axiomas, respectivamente. Se preparan también las dependencias
de Ratón y Victus, incluidas las tablas generadas. Para Camaleonas se
extraen las definiciones antiguas necesarias y se reducen imports.
Se conservan las pruebas del autómata, la optimalidad y el techo.
Los archivos de [esta carpeta](lean/) se toman íntegros.

`CACHE_VERIFICADA` permite indicar la carpeta `compiled` de una
compilación propia completa de esos 3020 módulos. **Esta opción
confía en los objetos externos**. La presencia de un `.olean` por
módulo y el cotejo de los fuentes por sí solos no certifican su origen.
Si además se usa `REANUDAR=1`, `SALIDA` puede ser una ejecución propia
interrumpida con la misma biblioteca y la misma compilación externa.
Cada prueba local reutilizada exige la misma clave de fuentes,
opciones, versión y dependencias locales, y las huellas del fuente
copiado, el objeto y el informe. Para una verificación independiente
se omiten ambas variables y se elige una salida nueva.

## Qué queda registrado

Las consultas de [Lean](control/LeerPruebas.lean) y el
[recorrido de términos](control/dependencias.py) producen
[dependencias.csv](evidencia/dependencias.csv) y
[modulos.csv](evidencia/modulos.csv) para las raíces indicadas en
[Lectura](LECTURA.md). La lista incluye auxiliares privados.
El control de [mínimos](control/Minimos.lean) se compara con
[minimos.csv](evidencia/minimos.csv) y el de [pagos](control/PagosPrueba.lean)
con [eval_pagos.csv](evidencia/eval_pagos.csv). El guion coteja también
el informe de axiomas. En las cuentas grandes se conservan los
resúmenes y las huellas necesarias para poder regenerar los datos
intermedios sin incluir los binarios en el repositorio.
