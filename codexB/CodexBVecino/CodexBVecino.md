# Codex B · El vecino hasta el impar 69

20 de diciembre de 2026 · HP · [Base F4-255](../../depuracion/fase4_20261218/CORTE_TERNARIO.md) · [Unión F4-259](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)

**Recuento exacto externo.** Raíz → cinco padres con cabecera 65535 →
subfamilias con 373 bits y \(b=0,\ldots,14\) tritos de \(t\) bajo el
padre \(x=r+589824t\). Se mejora estrictamente el saldo de cada uno
de los 75 cruces. La [unión de los 6800 padres](CodexBUnion300p.csv)
da cobertura mínima **superior a 99,999952719724 % en binario y
99,999955582107 % con 14 tritos**. Se mantienen los mismos padres por
encima del 99,99999 %. Ningún padre se agota.

Pendientes por mil millones con 14 tritos, redondeados a nueve decimales.

| Padre | F4-259 | Vecino hasta el impar 69 | Retirada neta |
|---:|---:|---:|---:|
| 65535 | 381,175657991 | 380,495935078 | 0,679722913 |
| 262143 | 444,972231142 | 444,178923425 | 0,793307717 |
| 327679 | 443,148775212 | 442,358802196 | 0,789973016 |
| 458751 | 444,204392089 | 443,412326916 | 0,792065173 |
| 524287 | 375,322853780 | 374,653612824 | 0,669240956 |

Los [enteros exactos](CodexBSaldo300p.csv) usan denominador
\(2^{373}3^b\). El resultado **300p sustituye a 300**, que sólo seguía al
vecino hasta la fecha 68. Ambos descuentos se calculan sobre F4-259.
Los otros 6795 padres conservan el saldo posterior a F4-259.

## De los relojes distintos al vecino

Se usa \(T(n)=n/2\) si n es par y \((3n+1)/2\) si es impar. Se continúa
también tras 1. Sean \(x+1=2^s a\), \(e\le d\le s\) e
\(2^d(y+1)=3^{d-e}(x+1)\). Para todo \(j\ge s\),
\[
      T^{j-d}y=T^j(x+1-2^e).
\]
Así se pueden reconocer coincidencias procedentes de la misma racha
inicial. Si a es impar y \(j\ge s+2\), la fórmula de parejas de
[F4-221](../../depuracion/fase4_20261218/VUELTA_VECINA.md) permite
reducir el caso \(d=5,e=2\) a \(x-1\). Con \(d=10,e=4\)
queda \(x-1\) o \(x-7\). [Demostrado en Lean](CodexBDesfase.lean).

Para \(X=T^j x,\ Y=T^j(x-1)\) se sigue una relación \(qY=pX+d\).
A fecha 16 se parte de \(3Y=X-2\). Los dos coeficientes son impares,
luego para \(i=X\bmod 2\) se tiene \(b=Y\bmod2=(i+d)\bmod2\).
Una arista a \(Q\,TY=P\,TX+D\) se certifica con
\[
 Q3^b p=qP3^i,\qquad Q(3^bd+qb)=q(Pi+2D).
\]
El estado 0 corta la búsqueda del vecino. El 1 acredita igualdad.
[Selección](CodexBSeleccion.py) mantiene las 90 relaciones previas y
sus aristas activas. Puntúa otras por el peso de los caminos que llegan
a igualdad entre las fechas 50 y 68, con pesos auxiliares 2 y 3.
Se añaden 210 relaciones. Los pesos sólo orientan la elección. Cada
arista de la [tabla](CodexB300.txt) se comprueba con enteros.

* [CodexBEnlace](CodexBEnlace.lean) demuestra el paso y la reunión.
  [CodexBTabla300](CodexBTabla300.lean) verifica la tabla completa
  mediante `decide +kernel`. `CodexBTabla300.correcta` carece de axiomas.
* [CodexBCasilla.padre](CodexBCasilla.lean) permite retirar toda la
  subfamilia por una detección a \(16+n\). Para el padre 262143,
  `fecha50` prueba la cita con el vecino para
  \(t=10776112454+2^{34}q\) y `fecha71` para
  \(t=22838253792937679+2^{55}q\), para todo \(q\ge0\).
  [Control de axiomas](CodexBAxiomasVecino.txt).

## Cómo cambia el recuento

El peso \(w\) cuenta los impares en los primeros j pasos. El control
previo de [F4-241](../../depuracion/fase4_20261218/TRES_ESTADOS.md)
usa diez cifras ternarias del destino hasta \(w=68\). El paso impar a
69 recupera la undécima, pues cambiar \(Z\) en un múltiplo de \(3^{10}\)
con la misma paridad cambia \((3Z+1)/2\) en un múltiplo de \(3^{11}\).
El control del vecino se puede mantener hasta consumir ese impar. Para
\(w\le68\) ya se tendría \(3^w<2^j\) a \(j=108\). Por eso bastan las
fechas de llegada a 69 entre 69 y 108.

[Dos motores](CodexBFrontera.cpp) calculan por retroceso las cuentas
de continuación sin el vecino a peso 69. Cada una de las 40 fechas
lleva 118098 residuos unidades y tres estados de signo. Las salidas
coinciden byte a byte. [CodexBRetorno](CodexBRetorno.cpp) lee esa
frontera y reconstruye además la tabla previa de fecha 68. Compara
dos recorridos, uno por continuaciones que quedan y el otro por las
que retira el vecino. Ambos recomputan el descuento para los cilindros
disjuntos de F4-217 y F4-221 con el seguimiento ampliado. Así se evita
contabilizar dos veces la misma reunión.

A fecha 34 se cotejan los 262144 prefijos, a 18 bits bajo el padre.
En 74609 hay ganancia binaria antes del cruce. Se mantiene la
clasificación anterior de los 112928 prefijos activos en 27054 grupos.
Si \(B,B_L,B_R\) son los saldos binarios sin prohibición, prohibiendo
el signo 0 o prohibiendo el 1, y \(C_L,C_R,C_{LR}\) las cantidades de
columnas que evitan D y L, D y R, o las tres, se usa
\[
   B_RC_L+B_LC_R-(B_L+B_R-B)C_{LR}
   =BC_{LR}+B_R(C_L-C_{LR})+B_L(C_R-C_{LR}).
\]
[CodexBSaldo](CodexBSaldo.py) recupera los 75 totales anteriores y
comprueba la monotonía de las partes disjuntas. Las retiradas de
F4-259 atañen a otros padres. Las cotas binarias de las otras
cabeceras bastan para garantizar que el peor padre sigue entre estos
cinco en cada nivel. Los recuentos, la selección y el cruce se
verifican externamente. Lean cubre el certificado aritmético y su
alcance para todos los miembros de la subfamilia.

## Reproducir en el HP

`CodexBReproducir.sh` requiere g++ con OpenMP y arquitectura little
endian de 64 bits. Usa una carpeta local nueva, de varios GB, y entre 1
y 5 hilos. El cuarto argumento opcional es una carpeta local con
`tabla68A`, `tabla68B`, `frontera69A` y `frontera69B`, cuyas huellas
también se validan. Se contrastaron las fronteras de ambos motores en
el HP y se repitió el recuento completo reutilizándolas.

```bash
d="$HOME/lab_A/codexB/CodexBVecino"
tmp=$(mktemp -d "$HOME/trabajoB/CodexBVecino_XXXXXXXX")
bash "$d/CodexBReproducir.sh" "$HOME/lab_A" 3 "$tmp/recuento"
python3 -B -I "$d/CodexBFormal.py" --laboratorio "$HOME/lab_A" --mathlib "$HOME/trabajoB/mathlib" --temporal "$tmp"
```

El control formal regenera la tabla a partir del texto y coteja el
archivo antes de compilar. Las fuentes del laboratorio se leen y
todo lo demás se crea dentro de la carpeta temporal.
