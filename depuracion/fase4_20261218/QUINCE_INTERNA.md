# Leonas y Vicuñas · Dos cuentas para cruzar tres lecturas

[Tablas de Codex B](../../codexB/CodexBQuince/CodexBQuince.md) ·
[Su corte en 36](../../codexB/CodexB36/CodexB36.md) ·
[Las lecturas de Astra](ESCALON_INTERIOR.md)

Se conservan el mapa \(T(x)=x/2\) en par y \((3x+1)/2\) en impar,
aun después de 1, y los 6800 padres \(x=r+589824t,\ t\ge0\).
Cada casilla retirada garantiza para cada x un \(0<y<x\) y
\(j,d\ge0\) con \(T^jx=T^dy\). Las casillas son clases de t
módulo \(2^{373}3^b,\ 0\le b\le14\). Tritos de trabajo y tritos
de t se contabilizan por separado.

## F4-329. La frontera que faltaba

Codex B subió el tope tardío de F4-321 a 15. El cambio empieza en
el impar 73. Se usa directamente su construcción de los conjuntos
de restos sensibles y su prueba de las puertas locales. El máximo de
la inversión tardía es de 16 impares. Se toman de B los 75 saldos de
los cinco padres en 36. Para valorar los **cambios** entre 36 y 47
y los pasos de 23 a 33 en el resto de los padres hacen falta también
dos tablas intermedias y las 126 respuestas de fecha posterior a 68.

En [dobleQuince](control/dobleQuince.cpp) se usa la representación de
[F4-324](INICIO_INTERIOR.md). En cada fecha j el sufijo tiene
\(389-j\) bits. Cada uno de los dos contadores se guarda en
\(1+\lfloor(389-j)/64\rfloor\) palabras de 64 bits, lo suficiente para
incluir \(2^{389-j}\). Sólo al superar una frontera de 64 se amplía
cada fila, de una en una. El contador de sufijos comunes se guarda en
un byte. En resto 1 el veto de 0 sólo admite el impar y el veto de 1
sólo el par. Se reconstruye en su caso la cuenta libre del hijo.
En resto 2 se transportan por separado los dos vetos y se acumula la
parte común únicamente por ramas sin veto nuevo. Al ampliar una fila
los datos de la capa siguiente siguen disponibles. Se lee en orden
creciente de peso, de modo que la rama impar conserva todavía su fila.

La memoria residente máxima del cálculo nuevo fue 11796192 KiB
en esta máquina. Las dos tablas y las 126 respuestas obtenidas
coinciden con las [tres huellas de B](../../codexB/CodexBQuince/CodexBHuellas.txt).
La implementación, la asignación de restos y la medición de memoria
son externas a Lean. Se reutilizan los resultados de B donde bastan
para la combinación. [Fuentes](evidencia/quince/fuentesB.sha256).

## F4-330. Cambios sin aumentar el denominador

* Entre los 6795, se mantiene el tope de 16 en los pasos de 23 a 33
  y el corte de columnas en 23. Hay 267925 respuestas con las dos
  lecturas de F4-325. Mejoran los 97344 prefijos vivos y ninguno
  se agota. Se conservan las claves y las columnas. Se valora por
  una parte el saldo entero con los ajustes parciales y por otra
  la ganancia de cada prefijo, corrigiendo ambas intersecciones.
* Para los cinco de cabecera 65535, los [avisos](evidencia/quince/avisos.csv)
  hasta 37, 44 y 47 se generan **antes** de consumir el impar 73.
  Se conservan ambas listas de F4-328. Los prefijos descartados en
  36 a precisión tardía 14 siguen descartados por inclusión. Las
  columnas dependen del destino en 36 y no cambian. Se vuelven a
  valorar únicamente las diferencias contra la frontera de 15. El
  recuento por fecha y el terminal coinciden por prefijo y signo.
  Se restan una sola vez del saldo en 36 de B las ganancias netas
  con esas mismas cifras tardías.

[Combinación y proyección](control/juntarQuince.py).
Restos mixtos por mil millones, redondeados a doce decimales.
La columna de 47 incluye las retiradas de 37 y 44.

| Padre | B en 36 | Ganancia hasta 47 | Resto en 47 |
|---:|---:|---:|---:|
| 65535 | 379,676716601788 | 0,030615624251 | 379,646100977537 |
| 262143 | 443,216207972320 | 0,035704715100 | 443,180503257220 |
| 327679 | 441,268881190177 | 0,035517851977 | 441,233363338200 |
| 458751 | 442,430786927831 | 0,035661619120 | 442,395125308711 |
| 524287 | 373,837953743043 | 0,030141812226 | 373,807811930817 |

## F4-331. Garantías de la unión

Frente a F4-328 bajan las 102000 entradas de abiertas. [288303](evidencia/quince/cruces.csv)
supera el 99,99999 % también con 12 y 13 tritos. Las coberturas de
la tabla se truncan hacia abajo. La media pondera a todos los padres
por igual. En binario el primer peor es 65535 y en mixto es 262143.

| b | Mínima superior a | Media superior a | Superan 99,99999 % |
|---:|---:|---:|---:|
| 0 | 99,999952824008 % | 99,999995704117 % | 6340 |
| 14 | 99,999955681949 % | 99,999996213578 % | 6354 |

Se conservan [36](evidencia/quince/previa.csv),
[37](evidencia/quince/union37.csv), [44](evidencia/quince/union44.csv)
y [47](evidencia/quince/union47.csv). Aumentar sólo las precisiones
de inversión con lectura finita deja la [barrera del reloj](LIMITE_RELOJ.md)
y las clases que resisten los tres pases. Las 446 filas por debajo
del objetivo mixto se refieren a la garantía de esta unión.

## Reproducción

Desde fase 4, con los cuatro directorios de intercambio anteriores.
Elegir un modo. Si están disponibles las fronteras `fr15` y `tb15`
junto con `altas15`, usar `reusar`. `datos` las genera con dos cuentas.
Ambos crean una salida nueva. `saldo` usa una salida existente y
revisa las [huellas](evidencia/quince/huellas.sha256) y las sumas,
sin ejecutar la programación dinámica.

```bash
insumos=("$directorio" "$catorce" "$interior" "$plazos")
bash control/comprobarQuince.sh reusar 4 "${insumos[@]}" "$salida" "$tablas15"
bash control/comprobarQuince.sh datos 4 "${insumos[@]}" "$salida"
bash control/comprobarQuince.sh saldo 4 "${insumos[@]}" "$salida"
```
