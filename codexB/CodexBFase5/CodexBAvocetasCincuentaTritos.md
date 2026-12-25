# Avocetas · De 14 a 50 tritos sin cambiar los 373 bits

24 de diciembre de 2026 · Codex B · [F4-362](../../depuracion/fase4_20261218/RECIBO_16.md)
· [Entrada de dieciséis](../CodexBDieciseis/CodexBDieciseis.md) ·
[Descuento](combinado/descuento.py) · [Contraste](combinado/contraste_descuento.py)
· [Enteros finales](combinado/descuento.csv).

## Qué se ha contado

Para \(x=r+589824t,\ t\ge0\), fijamos \(t\bmod2^{373}\) y
\(t\bmod3^b\). Una casilla cuenta como cubierta si **cada** origen
encuentra un positivo menor a fechas libres. Se continúa aplicando
el atajo \(T\) tras el 1. El reloj empieza en cero. El mapa divide
al par por dos y transforma al impar en \((3x+1)/2\).

Se heredan las cotas del [recibo publicado en el laboratorio](../CodexBDieciseis/CodexBUnion16.csv).
Son recuentos externos. Se refinan los 14 tritos en 50, sin abrir otra
vez las tablas grandes del recuento anterior. La nueva prueba usa
sólo las cotas de tamaños, sin suponer que conocemos las posiciones.
Para comparar se elevan las cotas previas multiplicando por \(3^{36}\).

| Tritos de \(t\) | Piso del peor, % | Piso de la media, % | Primero peor | Superan 99,99999 % con las cotas |
|---:|---:|---:|---:|---:|
| 14 | 99,999955747328 | 99,999996228052 | 262143 | 6354 |
| 50 | **99,999955784299** | **99,999996228424** | 262143 | 6354 |

La media equipondera los 6800 padres y se calcula sobre las sumas.
Se truncan doce decimales del porcentaje. Sobre los 14 tritos sin
refinar se conserva la cifra anterior. La diferencia entre cerrar
parte de una casilla y cerrarla entera es indispensable aquí.

| Padre con 16 entradas impares | Antes | Ahora |
|---:|---:|---:|
| 65535 | 379,085922049 | 379,052746580 |
| 262143 | 442,526719258 | 442,157008348 |
| 327679 | 440,582697901 | 439,168315122 |
| 458751 | 441,742439750 | 441,039012237 |
| 524287 | 373,256325163 | 372,358372808 |

Cota superior en partes por mil millones que quedan abiertas, redondeadas
por separado. En el peor aún sobran unas 342,157 partes por mil millones
sobre la meta. El [límite de F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
sigue vigente.

## Un coste por columna de tritos

Sea \(U=16\), los dos tritos incluidos en el padre más los 14 del
índice. Desde \(z=Tx\), invertir \(P=17\) entradas impares.
Una inversión de este tipo puede agrupar \(a-1\) pares y un impar.
Da \(c=(2^a z-1)/3\), entero positivo cuando es posible. Para
consumir \(p\) impares el mínimo \(L_p(z)\) depende sólo de
\(z\bmod3^p\). \(L_0=0\). Para \(p>0\) vale infinito en múltiplos
de tres. En las demás entradas
\[
 L_p(z)=\min_{a\ge1,\ 2^az\equiv1\bmod3}
           \{a+L_{p-1}((2^az-1)/3)\}.
\]
Es la descomposición por la primera inversión impar. Se detiene al
consumir el último impar, sin exigir que el resultado siga siendo
unidad módulo tres.

Con \(z=3u+2\), comparar la inversión inmediata y dos pares
seguidos del mismo problema en \(4z=3(4u+2)+2\).
Se calcula el mínimo de los primeros \(2^k\) intentos por duplicación.
Si el intento más allá de la lista ya cuesta al menos el máximo de
los mínimos hallados, la tabla es exacta. Para \(z=3u+1\) primero
hay que duplicar. [El control](combinado/contraste_descuento.py)
enumera en cambio los \(a\) sucesivos y usa el coste mínimo restante
\(p-1\). Se comprueba que basta el límite usado.

La tabla final tiene \(3^{16}=43\,046\,721\) posiciones con \(z=2\bmod3\).
En éstas el mayor mínimo es **37**. En cada padre, \(z\bmod27\)
viene de \(r\bmod9\), y \(t\bmod3^{14}\) recorre una vez cada
una de las \(3^{14}\) posibilidades restantes. Por tanto la distribución
del coste \(s=L_{17}(Tx)\) se reutiliza para 1360 padres de cada tipo.

En los cinco padres de peso 16 se mejora la elección. El destino
es \(T^{16}x=3^{16}(x+1)/2^{16}-1\). Desde \(T^{16}r\) invertir
quince impares en \(15\le j\le23\) pasos y quedarse con los centros
\(c\) no divisibles por tres. Desde \(T^{16}x\) se llega entonces
a \(c+2^j3^3 t\). Para cada columna tomar el menor
\[
 s=j-15+L_{17}(c+2^j3^3t).
\]
La lista incluye el camino de regreso a \(Tx\), de longitud 15.
Limitar \(j\) da una cota válida aunque hubiera opciones mejores.
El reloj inverso total es \(s+15\) con 32 impares. En el primer
método era \(s\) con 17 impares. En los dos casos el exceso de
pasos sobre la fecha propia es \(s-1\), con 16 impares más.

## De un coste a una cantidad exacta de continuaciones

El centro alcanzado cambia por una potencia de dos al aumentar en
una unidad el cociente tras los 14 tritos. Al fijar además los 373
bits se multiplica ese paso por otra potencia de dos. Luego los
siguientes seis tritos del centro recorren los 729 restos una vez,
por permutación. Es una cuenta uniforme en columnas, independiente
de la distribución de paridades en una órbita individual.

Después de \(i\) tritos extra y \(a\) nuevos pasos inversos, el precio es
\[
                 \rho=2^{s-1+a}/3^{16+i}.
\]
Si es menor que uno, el socio cumple \(0<y<x\). En efecto, quitando
el término aditivo en la inversión resulta \(y\le\rho(x+1/3)\) con
fecha propia 1, o \(y<\rho(x+1)\) con fecha 16 en los cinco.
Para \(16\le V\le52\) se comprueba en enteros
\(82\cdot2^{\lfloor\log_2 3^V\rfloor}<81\cdot3^V\).
En el primer caso \(x\ge27\) y en el segundo \(x\ge65535\).
La fórmula afín de la palabra inversa se eleva en cada clase aceptada.
Los pasos inversos mantienen la positividad.

Agrupar las 36 cifras restantes en seis bloques de seis. Si ya se
cruzó, se cuentan todas las continuaciones. En cada bloque, para
cada uno de los 729 restos, mirar \(i=1,\ldots,6\) pasos impares.
Si en alguno el mínimo de pasos basta para cruzar, se cuenta el
bloque entero. De lo contrario, si se puede continuar, se usa una
palabra que minimiza el coste de seis impares y se repite. Fijado
el bloque, la pendiente al cambiar el cociente sigue siendo una
potencia de dos porque se han eliminado exactamente seis tritos.
Esto justifica sumar sin independencia probabilística y sin contar
dos veces ninguna continuación. Se obtiene un número \(G(s)\) de
éxitos garantizados entre \(3^{36}\). La política puede perder
otros éxitos. El cálculo de los bloques se contrasta por árboles.

La garantía más baja es
\(G(37)=8\,647\,118\,138\). En particular **cada** casilla antigua
contiene al menos esa cantidad de subcasillas resueltas por encuentro
en la fecha 1, aun sin conocer su situación en el recibo.
Se usa que \(G\) decrece en sentido amplio. Los cinco disponen además
de la mejora en la fecha 16.

## Cómo se evita descontar dos veces

Sea \(A\) una cota de abiertas entre los \(2^{373}\) restos binarios,
y \(M\) la cota mixta a 14 tritos, con \(M\le3^{14}A\). Tomar la
unión de las coberturas conocidas. Quedan a lo sumo \(M\) casillas
y en cada columna ternaria quedan a lo sumo \(A\). El segundo hecho
se debe a que un resto binario cerrado sigue cerrado en cualquier
columna. Basta que existan ambas coberturas con los tamaños indicados.

Sea \(H_s\) el número de columnas de coste al menos \(s\) y
\(F_s=3^{36}-G(s)\), no decreciente. Para \(17\le s\le37\), con
\(F_{16}=0\), una cota nueva en el denominador \(2^{373}3^{50}\) es
\[
               \sum_{s=17}^{37}(F_s-F_{s-1})\min(M,A H_s).
\]
En efecto, cada casilla abierta de coste \(k\) aporta a lo sumo
\(F_k\) y aparece sólo en las capas \(s\le k\). El generador llena
primero las columnas de coste más alto. El segundo programa utiliza
la suma mostrada.

* Para los cinco se usan [ambos saldos individuales](../CodexBDieciseis/CodexBSaldo16.csv).
* En los demás padres, para los límites individuales se toma como
  \(A\) el máximo a cero tritos y como \(M\) el
  [saldo de los 446](../CodexBDieciseis/CodexBPendientes16.csv) si
  existe, o \(\lfloor(2^{373}3^{14}-1)/10^7\rfloor\) en los restantes.
  La última sustitución sirve para el umbral y el peor. Puede ser una
  cota mucho más holgada que el saldo individual real.
* Para la **media** se separan los cinco y en los 6795 restantes
  se suman \(A,M\) a partir del recibo. En cada capa se toma el
  máximo de \(H_s\) sobre los cinco restos módulo nueve. Es válido
  porque la suma de los mínimos es a lo sumo el mínimo de las sumas.
  Se conserva así la información agregada anterior.

La [medición](combinado/descuento.jsonl.gz) lleva las diez distribuciones
de costes, las ganancias y las cotas para todos los padres. La prueba
de la transferencia es escrita. Los conteos son exactos para el
procedimiento dado y se comprueban de dos formas. Quedan fuera de
Lean la ejecución de las tablas y el recibo heredado.
