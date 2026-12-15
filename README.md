# Laboratorio de la conjetura de Collatz

Este repositorio reúne pruebas escritas, formalizaciones parciales en Lean 4 y recuentos reproducibles en Python. **La conjetura de Collatz sigue abierta.** Cada ficha indica qué mapa utiliza y dónde se aplican sus conclusiones.

- [Estado de la investigación](ESTADO_INVESTIGACION.md) y [guía por tarea](RutaTeoremas.md).
- [Método de fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md), [balance de cada mejora](depuracion/zorro20261213/TANDAS.md#balance-de-cada-mejora) y [tablas A/B/C/D](depuracion/zorro20261213/TABLA_FASE3.md).
- [Mapa de afirmaciones](depuracion/mapa20261011/LEEME.md). Después de descargar el repositorio, abre [el archivo HTML](depuracion/mapa20261011/MapaDependenciasComplex.html) en un navegador. Incluye una copia de consulta que funciona sin conexión.

## Qué conecta la fórmula en la copa del árbol

**15 de diciembre de 2026.** Para cada mejora de la fórmula seguimos el mismo origen, identificamos las familias que se conectan y escribimos qué falta para cerrar el argumento. En [Ratón y Leonas](depuracion/zorro20261213/CIERRE_FECHAS.md) bastaría que cada origen pendiente tuviera alguna fecha de encuentro afín con un positivo menor. La fecha puede depender del origen. Ningún plazo fijo sirve para todo un padre.

En el [paso 30](depuracion/zorro20261213/ENLACES_POSTERIORES.md), de las 44 665 360 subclases que siguen en pie, 5 099 512 ganan un enlace al admitir visitas de los pasos 26 a 30. Al incluir los descensos se reducen a un menor 76 836 094 de las 111 411 200 subclases de los 6800 padres. Quedan 34 575 106 sin esa reducción al corte. La [garantía del 6,76 %](depuracion/zorro20261213/COCIENTE_VIVAS.md) se refiere a quienes siguen en pie en cada horizonte desde 30.

El [balance por animal](depuracion/zorro20261213/RECORRIDO.md#balance-del-15-de-diciembre) distingue estas cuentas, las equivalencias demostradas y los enlaces que siguen abiertos.

## Publicación y sucesiones del 15 de diciembre de 2026

El [preprint de Gatas y Ratón](https://doi.org/10.5281/zenodo.25220569) reúne el teorema de altura, los [plazos óptimos](depuracion/zorro20261213/PLAZOS_FUSION.md) y el [tamaño de la primera visitante](depuracion/zorro20261213/ROTACION_VISITA.md). El [suplemento](https://zenodo.org/records/25220569/files/said-duran-2026-four-steps-supplement.zip?download=1) contiene las fuentes, 49 archivos Lean 4.32.2 y los controles en Python. La aproximación a los supremos por rotación es una prueba escrita con verificaciones finitas.

Las [dos candidatas a la OEIS](depuracion/oeis20261215/README.md) registran la primera visita de un menor con j≤i y los orígenes con visita anterior al descenso. Se cotejaron hasta n=100000, sin exigir fusión con el vecino ni tope fijo para j. Pendientes de revisión y sin envío a la OEIS.

## Resultados del 14 de diciembre de 2026

En la [selección de Tritonas](depuracion/zorro20261213/TABLA_FASE3.md#selección-de-tritonas), el censo de H=26 sigue a los mismos 5592405 orígenes al ampliar el plazo. La cobertura conjunta pasa de 79,19 % a 80,54 % al añadir un paso y a 84,04 % al añadir cuatro. Quedan 1163993, 1088280 y 892779 preguntas respectivamente. Son recuentos finitos.

En [Gatas y Ratón](depuracion/zorro20261213/CONTINUACIONES.md), bajo las hipótesis de suelo, techo y fusión equilibrada de la ficha, un fallo del certificado de transferencia en la primera visita de un paso exige L≥276307 y una aproximación entre logaritmos de exponente 1907/593. La prueba de esta condición cubre las 29609 longitudes que quedaban abiertas en la escala 2372. Falta excluir la aproximación. La ficha distingue la prueba escrita, los dos cálculos independientes y los pasos verificados en Lean.

## Consultar la base

La base [afirmaciones.db](afirmaciones.db) se distribuye con Git LFS. Si la copia local contiene sólo el puntero, desde la raíz del repositorio y con Git LFS instalado ejecuta

```sh
git lfs pull --include="afirmaciones.db"
```

También se puede regenerar desde el [registro versionado](depuracion/coherencia20260913/registro.json) y los [lotes de fase 3](depuracion/zorro20261213/series.json) con `python3 -B guardarafirmaciones.py`. El generador reemplaza la base local tras validarla. La base ocupa unos 657 MiB.

Para consultar los enlaces de los pasos 26 a 30 en la misma población, ejecuta

```sh
python3 -B depuracion/zorro20261213/consultar.py --conteos --serie enlaces_posteriores --indice 30
```

Para consultar el cruce de cuatro sitios por palabra y hasta 52 pasos de observación, ejecuta

```sh
python3 -B depuracion/zorro20261213/consultar.py --abcd --serie abc_sitios_continuacion --indice 4 --plazo 52
```

La salida compara 476131 longitudes. La columna `quedan_inicial` vale 29609 y `quedan_final` vale 0. La [guía de las series](depuracion/zorro20261213/VARIACIONES.md) explica cómo recuperar los votos individuales.
