# Cuántas veces cambia la primera pareja de una misma semilla

Codex B · Fase 5 · R339–347 · 22 de diciembre de 2026  
[Inicio](README.md) · [La primera pareja](CodexBFechaDeUnaPareja.md) · [Corrección con signo](CodexBCorreccionEntreParejas.md) · [Cuatro por franja](CodexBCuatroCambios.md)

Astra sugirió estudiar el cambio de pareja al ensanchar la lectura
de una sola rama. Recuperé su nota `PERDICES_PARA_CODEX_B.md` del
escritorio del HP. Usé como indicios las afirmaciones 318, 321 y 322
del mapa del laboratorio. Las pruebas de esta serie parten de las
fuentes citadas aquí.

## Qué se cuenta

Usamos \(y_i=T^i x\), con \(T\) igual a la mitad en pares y a
\((3x+1)/2\) en impares. Se sigue tras el uno. La tira de paridades
tiene \(s_i=y_i\bmod2\). Escribimos \(S_j\) para el número de unos
anteriores a j. La posición inicial es cero.

A ancho k se comparan las k paridades que empiezan en cada posición
de 0 a k. Dos dibujos coinciden si y sólo si los dos enteros son
iguales módulo \(2^k\). Se llama **limpio** al ancho en que todos
son distintos. En otro caso se guarda la primera pareja \((i,j)\),
con \(i<j\), escogiendo el primer j en que se repite un dibujo.
El índice i es único porque los anteriores a j eran todos distintos.

**Demostrado en Lean.** Una pareja que aparezca como primera a
cualquier ancho se estrena justo a ancho j. El anterior \(j-1\)
es limpio. Si los enteros son distintos, la pareja ocupa exactamente

\[
                 j\le k\le m,\qquad m=v_2(|y_j-y_i|).
\]

El ancho \(m+1\) vuelve a estar limpio. Si los dos enteros son el
mismo, la pareja permanece para siempre. Un **cambio** se registra
una vez, al pasar de limpio a ocupado. Una **alarma aparente** es
un cambio que termina. [Comienzo y unicidad](cruces/CodexBElInicioDeCadaCambio.lean)
· [Fin de la pareja](cruces/CodexBUnaSolaParejaAdelanta.lean).

## De una pareja a la siguiente

Si se observan dos primeras parejas \((i,j),(r,t)\) con \(j<t\),
la primera es aparente y se cumple la desigualdad estricta

\[
                  t>m+\min(i,r)+\gcd(j-i,t-r).
\]

No hace falta que sean consecutivas. El salto se mide desde el
**último** ancho de la primera. Para ver la razón, llámese g al MCD,
\(j-i=g(A+1)\) y \(t-r=g(B+1)\). Si fallara la desigualdad,
se podría leer cada g posiciones desde \(X=i+m-gB\), que estaría
a la derecha de ambos inicios o justo en ellos. En la nueva tira L
se ve \(L_z=L_{A+1+z}\) para \(0\le z<B\), y
\(L_z=L_{B+1+z}\) para \(0\le z\le A\). La segunda igualdad
permite deslizar una suma de \(B+1\) términos desde 0 hasta \(A+1\).
La primera cancela los B primeros sumandos. Quedan iguales los
dos términos correspondientes a \(s_{i+m},s_{j+m}\), precisamente
donde se rompió el empate. [Argumento para tiras](cruces/CodexBLaDistanciaEntreCambios.lean)
· [Salto para T](cruces/CodexBElSiguienteSegundoIndice.lean).

Hay otra restricción al ordenar primeras parejas por su segundo
índice. Si tres primeros índices caen entre \(b/2\) y b, sus
períodos \(p=j-i,q=t-r,d\) satisfacen

\[
                       p<q<d,\qquad p+q\le d .
\]

En b empiezan tres bloques dobles. Si d fuese demasiado breve, los
tres forzarían una rotación del primero por \(d-q\) posiciones.
Se repetiría un dibujo antes del j elegido. La prueba admite \(b=0\).
Al agrupar por las dos escalas binarias de \(i+1\) y \(j-i\)
quedan a lo sumo dos parejas por casilla. [Bloques dobles](cruces/CodexBTresBloquesDobles.lean)
· [Giro](cruces/CodexBGirarAdelantaLaPareja.lean) · [Suma de períodos](cruces/CodexBFibonacciEnLasPrimerasParejas.lean)
· [Casillas](cruces/CodexBCuantasParejasTomaUnaSemilla.lean).
El [recuento por franjas](CodexBCuatroCambios.md) reduce las dos escalas a una.

## Hasta dónde leer para cerrar toda la parte aparente

Para \(x<2^H,\ H\ge1\), cada alarma aparente satisface

\[
 j\le m,\quad 306m<306H+179S_j,\quad
 m\le J(H)=\left\lfloor\frac{306H-1}{127}\right\rfloor .
\]

Se usa la cota \(3^{306}\le2^{485}\) comprobada por el núcleo,
junto con la [cota para dos dibujos iguales](CodexBDosCopias.md).
Si \(306m\ge306H+179S_j\), los dos enteros ya han de ser iguales.
El último paso usa \(S_j\le j\le m\).
[Última alarma posible](cruces/CodexBLaUltimaAlarmaAparente.lean).

La lista de aparentes se calcula entera con \(y_0,\ldots,y_J\).
Después de J, un ancho está limpio exactamente cuando los enteros
hasta esa fecha son distintos. La lista de **todos** los cambios
tiene a lo sumo una fila adicional. Esa fila existe si y sólo si la
trayectoria repite un entero y su j es la primera fecha en que sucede.
[Lista y equivalencia](cruces/CodexBUnaListaDeTodosLosCambios.lean).

Este es el límite de la reducción finita. Se conoce el tope de la
parte aparente aun si el viajero escapase. Quedan por demostrar
la existencia de la fila real y el ciclo al que pertenece.

## Recuento exacto en las cabeceras

Raíz → 6800 padres \(P_r(t)=r+589824t\) → sólo \(t=0\), un viajero
por padre. Es una muestra de representantes. Ningún conteo de esta
sección se extrapola a todos los miembros de esos padres.

| Alarmas aparentes | Representantes |
|---:|---:|
| 1 | 2931 |
| 2 | 3459 |
| 3 | 405 |
| 4 | 5 |

De las 11 084 diferencias firmadas \(y_j-y_i\), 10 873 son positivas
y 211 negativas. Los 6800 viajes terminan repitiendo el entero 2.
El máximo j aparente es 17, alcanzado entre otros por 581883.
El máximo m es 19, alcanzado por 508399.

El padre 327679 muestra el peligro de confundir los dos plazos.
El representante tiene una sola alarma, \((0,1)\) hasta ancho 15.
El primer entero repetido aparece en \((127,129)\). En 40795
se ven \((0,1),(0,4),(1,7),(7,11)\) con extremos 1, 4, 7, 12
y la pareja real es \((135,137)\).

[Programa](control/CodexBCambios.py) · [Resumen](evidencia/CodexBCambios.txt)
· [Las 17 884 filas](evidencia/CodexBCambios.csv). Cada ancho hasta
\(J+1\) se contrasta entre ventanas literales y residuos. Una segunda
cuenta recorre todas las diferencias hasta la primera repetición real
sin usar J para truncar. La columna m queda vacía en la fila real.

```sh
python3 -IB control/CodexBCambios.py
python3 -IB control/CodexBCambios.py --tabla
```
