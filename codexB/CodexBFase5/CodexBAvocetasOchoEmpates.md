# Avocetas · Los ocho empates de la lectura inversa completa

Codex B · [El control de fase inicial](CodexBAvocetasExcesoSinDistancia.md)
· [Primera discrepancia](CodexBAvocetasPrimerDesacuerdo.md)
· [La separación de nueve](CodexBAvocetasClaveDelDesacuerdo.md).

Se parte de la raíz del [lector inverso](CodexBAvocetasCaminoInverso.md)
del mapa abreviado \(T\). Se considera toda la fase normalizada
\([1,3)\), incluidos los intervalos que no permiten iniciar la
franja original. Se exige \(0\le h\le6\) en el tramo leído,
\(q=3^h\), y se pregunta por los estados con \(q=1,\ D>0\).

**[R2071](cruces/CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.lean) da la tabla completa**, sin cota previa sobre la distancia.
Los intervalos incluyen el extremo izquierdo y excluyen el derecho.
En cada fila \(T^r z=T^r(z+D)=y\) con el mismo número de impares.

| \(r\) | \(D\) | Fase normalizada | \(z\) | \(y\) |
|---:|---:|---|---:|---:|
| 4 | 1 | \([8/3,3)\) | 2 | 2 |
| 5 | 1 | \([2,8/3)\) | 22 | 20 |
| 32 | 9 | \([512/243,131072/59049)\) | 3 844 034 294 | 3 120 703 355 |
| 33 | 6 | \([1024/729,262144/177147)\) | 2 562 689 529 | 3 120 703 355 |
| 34 | 12 | \([2048/729,524288/177147)\) | 5 125 379 058 | 3 120 703 355 |
| 34 | 13 | \([2048/729,524288/177147)\) | 5 125 379 058 | 3 120 703 355 |
| 35 | 8 | \([4096/2187,1048576/531441)\) | 26 323 411 617 | 24 041 409 761 |
| 37 | 11 | \([16384/6561,4194304/1594323)\) | 80 910 866 646 | 55 422 469 370 |

Por [R2068](cruces/CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja.lean) y [R2069](cruces/CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura.lean) se comprueban las dos visitas de cada ejemplo
y el estado íntegro al leer sus bits hacia atrás. [R2070](cruces/CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate.lean) exige en
cada regreso a \(q=1\) con distancia positiva una de las filas, con
la fecha, los dos numeradores y el denominador exactos. El control
falla si quedan ramas al agotar la profundidad. [R2071](cruces/CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.lean) ejecuta la
prueba con 131 pasos disponibles en el núcleo de Lean.

Sólo la fila de distancia seis corta el intervalo inicial \([1,3/2)\).
Si se busca la primera discrepancia de un comienzo admisible, sólo
la distancia nueve supera el filtro \(D\equiv3\bmod6\), pero falla
[el corte de nueve cuartos](CodexBAvocetasClaveDelDesacuerdo.md).
No se extiende esta clasificación a excesos arbitrarios.
