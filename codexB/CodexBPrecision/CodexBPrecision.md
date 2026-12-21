# Codex B · Un trito interno adicional sin triplicar la tabla

20 de diciembre de 2026 · HP · [F4-240 y F4-241](../../depuracion/fase4_20261218/TRES_ESTADOS.md) · [F4-278](../../depuracion/fase4_20261218/PESO_VECINO.md) · [F4-307](../../depuracion/fase4_20261218/CASAS_TRITOS.md)

**Recuento exacto externo.** Raíz → 6800 padres
\(x=P_r(t)=r+589824t\) → subfamilias de 373 bits y \(b=0,\ldots,14\)
tritos de \(t\). En cada casilla retirada cada \(x>1\) comparte órbita con
algún \(0<y<x\) con relojes libres. \(T\) divide los pares por dos y
aplica \((3x+1)/2\) a los impares, también después de 1.

## 1. Los cinco de peso 16

Conservar F4-307 en los 6795 padres de peso menor y cambiar la
precisión interna en los cinco restantes. La [unión](CodexBUnionCinco14.csv)
y las [75 sustituciones](CodexBCinco14.csv) dan los siguientes pisos.
Se truncan hacia abajo a doce decimales del porcentaje.

Tritos de t | Peor padre | Cobertura mínima superior a | Media superior a | Superan 99,99999 %
---:|---:|---:|---:|---:
0 | 65535 | 99,999952774125 % | 99,999995688954 % | 6340
14 | 262143 | 99,999955633213 % | 99,999996200208 % | 6349

[Abiertas por mil millones](CodexBCinco14.txt) al nivel 14, redondeadas.

Padre | F4-307 | k máximo 14 | Retirada neta
---:|---:|---:|---:
65535 | 380,495935078175 | 380,058143636605 | 0,437791441570
262143 | 444,178923425250 | 443,667866394941 | 0,511057030309
327679 | 442,358802195674 | 441,849896056202 | 0,508906139472
458751 | 443,412326916386 | 442,902157808177 | 0,510169108209
524287 | 374,653612824015 | 374,222546010406 | 0,431066813609

Quedan casillas en los 6800 padres. El objetivo es bajar de 100 en
el peor. Por [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
el tipo de certificado de esta ficha, a solas, tiene una barrera
por encima de 100 en los cinco. La mejora mide cuánto se puede
cerrar antes de aplicar una regla de otra clase.

## 2. Qué cambia y hasta dónde llega la prueba en Lean

Para \(Z=T^jx\), \(w=w_j(x)\) impares y \(S=7863w-4961j>0\), tomar
\[
 k=\min(14,\max(10,w-58)),\qquad
 G_k(V)=\max_{T^l y=V,\,y>0,\,p=w_l(y)\le k}(7863p-4961l).
\]
La ruta vacía da cero. Se conserva la transición de F4-240 y F4-241.
Las cuatro comparaciones estrictas, en orden, son

* \(G_k(Z)>S\), que elimina el prefijo,
* \(G_{k+1}(3Z+1)>S+7863\), que impide leer impar,
* \(G_k((Z-1)/2)>S-4961\), que tras el impar prohíbe el signo 0,
* \(G_{k+1}(3Z+2)>S+7863\), que tras el impar prohíbe el signo 1.

El signo es la paridad en el primer sitio de resto 1 módulo 3,
incluido el actual cuando corresponda. Con \(S\le7863\) se añade el
veto de 0 al llegar. Los dos vetos juntos retiran. El orden de
combinación y consumo es el de F4-239. En \(j=389\) basta que una
de ocho prolongaciones sobreviva los tres pasos y el directo en 392
para quedar abierta. Se conserva el criterio anterior a la fecha 16.

El cambio empieza en el impar 72. La pregunta de cada fila es
legítima porque cada paso impar adicional aporta un trito de Z.
Dado un residuo de \(Z\bmod3^k\), un par lo lleva a \(Z/2\) en ese
módulo y un impar determina \((3Z+1)/2\bmod3^{k+1}\). La división
en esa fórmula es por la unidad 2. El parámetro externo t mantiene
exactamente su precisión inicial. Para una inversión de ganancia
positiva se tiene \(p\le15\) y \(l\le23\). Su legalidad depende
de \(V\bmod3^p\) por las divisiones inversas sucesivas, cada una
con numerador positivo si se invierte un impar legal.

**Demostrado en Lean.** [CodexBPrecision.lean](CodexBPrecision.lean)
reutiliza los teoremas de [PrecioSigno](../../depuracion/fase4_20261218/lean/PrecioSigno.lean).
En una ventaja estricta con \(j+e\le393,\ p\le l\),
\[
 7863(w+g)<4961(j+e)+7863p-4961l\le4961\cdot393+2902p .
\]
Con \(p\le40\) se tiene \(w\le262\). Sirve la segunda disyuntiva de
PrecioSigno.retirar. Con \(p\le21\) se tiene incluso \(w<256\).
Así las cuatro reglas locales con sus hipótesis de visita, paridad y
signo han quedado verificadas. Desde peso 256 basta recordar el
resto módulo 3 con los vetos anteriores. Ambos programas saturan en
258. El caso \(x<65536\) se remite a F4-156 como en F4-240.
El recuento y la compresión de estados son externos.
[Versión, huellas y axiomas](CodexBLean.txt).

## 3. Dos formas de guardar las excepciones

**Prueba escrita de la primera compresión.**
[CodexBCompacta.cpp](CodexBCompacta.cpp) usa \(q=2^jZ\bmod3^k\).
Un par conserva q, un impar lo transforma en \(3q+2^j\). Si k ha
llegado a 14, el impar borra la diferencia entre los tres
levantamientos de una clase de q módulo \(3^{13}\). Hasta ese impar,
los tres valores tienen la misma acción sobre el signo y el mismo
peso. Basta reservar tres posiciones si en **alguna** fecha posible
una de las cuatro comparaciones da respuestas distintas. Se incluyen
las fechas terminales hasta 392. Los pesos o fechas inalcanzables
que se incluyan por exceso sólo cuestan memoria.

Para localizar esas posiciones se evalúan \(G_k\) por el primer
impar en la inversión. A partir de z, si los primeros \(i-1\)
pasos se limitan a duplicar y el siguiente deshace un impar, el
resto es \((2^iz-1)/3\) y la ganancia inicial \(7863-4961i\).
Basta \(4961i<7863k\). Se consideran todos los i legales.
Se marcan primero los restos físicos con alguna diferencia de
umbral entre sus tres levantamientos. Después se trasladan por
\(2^j\) sólo cuando una comparación cambia de valor. Para
\(S>7863+(k+1)2902\) no cambia ninguna. Los contadores suman en
base \(2^{64}\) y se controla el acarreo final.

**Segundo recorrido.** [CodexBFisica.cpp](CodexBFisica.cpp) usa
las palabras inversas explícitas de Astra, la transición anterior
de diez estados y su condensación. Las sumas se hacen en base
\(2^{32}\), con Z físico. Se calcula la terna de continuaciones
por cada uno de los tres levantamientos y se guardan los valores
adicionales si difieren después de sumar. Cuando todos los umbrales
son inactivos y los tres hijos pares ya tienen la misma terna, la
terna común basta. Los hijos impares coinciden en Z módulo \(3^{14}\).
La [preparación](CodexBPreparar.py) amplía únicamente el índice de
las palabras y el tope admitido en una copia local de palabrasSigno.

**Medición.** Con k máximo 14, en la fecha 240 el primer programa
reservó 95 659 380 posiciones base y 1 742 920 adicionales. Las
filas y sus índices ocupaban 8590 MB decimales en ese punto.
No es una medida de la memoria total del proceso.

## 4. Controles del recuento

Con k máximo 13, la primera compresión ya reproduce byte por byte
ambas tablas de [F4-278](../CodexBVecino/CodexBVecino.md). Con 14,
los dos recorridos coinciden en los 147 386 304 bytes de la fecha
68 y en los 680 244 480 bytes de las 40 llegadas al impar 69,
de 108 a 69. [Huellas de ambas tablas](CodexBHuellas14.txt).
El programa también admite una lista de consultas de fechas 69 a
389 mediante [CodexBLectura.hpp](CodexBLectura.hpp).

Se reutiliza el [retorno del vecino](../CodexBVecino/CodexBRetorno.cpp)
con los 300 estados verificados de F4-278. Hasta el impar 68 siguen
bastando los diez tritos internos de antes. Las 40 filas ya
incluyen todos los cambios a partir de 69. Para el cruce de fecha
34 se mantienen las clases y las columnas de F4-255. El cálculo
directo de supervivientes y el de pérdidas por el vecino se cotejan
antes del producto ternario. Se descuenta cada prefijo previo
una sola vez. En [CodexBCinco.py](CodexBCinco.py) se comprueba que
las tres partes por signo se reducen o se conservan, y que la
aportación anterior por padre y nivel coincide con F4-278.
Las retiradas de F4-281 y F4-307 afectan a otras cabeceras.
El máximo binario anterior en las demás cabeceras, multiplicado
por \(3^b\), queda por debajo del nuevo máximo en cada nivel.
[Huellas del control](CodexBHuellasCinco.txt).

## 5. Reproducción en un directorio del HP

Para el [control formal](CodexBFormal.py) basta Lean 4.35.0-rc2.
El [control de los cinco padres](CodexBRepetirCinco.sh) toma como
entrada el directorio local completo producido por el control del
vecino. En caso de disponer de ese directorio, se omite la línea
que lo genera. Los directorios de salida se crean nuevos.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
lab="$HOME/lab_A"
d="$lab/codexB/CodexBPrecision"
w=$(mktemp -d "$HOME/trabajoB/precisionB.XXXXXXXX")
python3 -I -B "$d/CodexBFormal.py" --laboratorio "$lab" --temporal "$w"
bash "$lab/codexB/CodexBVecino/CodexBReproducir.sh" "$lab" 4 "$w/vecino"
bash "$d/CodexBRepetirCinco.sh" "$lab" 4 "$w/vecino" "$w/cinco"
```
