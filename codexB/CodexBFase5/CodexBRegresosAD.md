# Qué tendría que repetirse y las dos formas de subir

Codex B · Fase 5 · R191–198 · 22 de diciembre de 2026  
[Cinco letras](CodexBCincoLetras.md) · [Mapa de valles](CodexBValles.md) · [Control](evidencia/CodexBCincoLetras.txt)

## R191–194 · Circuitos obligatorios en una sola trayectoria

Se parte de un sitio \(w\bmod9\in\{2,8\}\). U avanza al siguiente sitio. Elegimos \(b\in\{0,1,2,3,4\}\) y observamos en cada posición un dibujo de \(b+1\) letras. Los vértices son esos dibujos. Un enlace se lee con una letra más, de modo que conserva los relojes del paso de U. Conservamos los enlaces que aparecen arbitrariamente tarde **en este viaje**. Un circuito es simple cuando no repite un vértice antes de cerrar.

**Demostrado en Lean.** El viaje evita el 1 si y sólo si en este grafo hay un circuito simple de \(d\le5\cdot4^b\) enlaces con \(3^P>2^L\), sumando sus P salidas impares y sus L pasos de T. Cada enlace del circuito reaparece. La demostración permite que aparezcan separados. [Enunciado preciso](cruces/CodexBCircuitoQueInsiste.lean).

1. En una cola de la trayectoria se elige por cada dibujo su menor representante entero presente. Se avanza un enlace real de U y se reemplaza el resultado por el mínimo del dibujo siguiente. Éste nunca es mayor. Si se cambia, se quitan al menos \(9\cdot2^l\) unidades, donde l es el reloj de los b enlaces siguientes. La lista finita de representantes tiene un circuito simple. [Mínimos](cruces/CodexBMinimosPorDibujo.lean).
2. Si el viajero evita el 1, todas las alturas de T son al menos \(M=589824\). La desigualdad \((3M+1)^{1636}<2^{2593}M^{1636}\) controla cada paso impar. Al multiplicar y cancelar la altura de salida del circuito, se obtiene \(1636L\le2593P\). Como \(P\le d\le1280<1636\), se deduce \(665L\le1054P\) usando \(2593\cdot665-1636\cdot1054=1\). Finalmente \(2^{1054}<3^{665}\). [Cuentas enteras en el núcleo de Lean](cruces/CodexBPendienteDeLosSitios.lean).
3. Alguna sustitución en la vuelta es estricta. En caso contrario el propio viajero entraría en un período corto. [Circuito de mínimos](cruces/CodexBCircuitoDeMinimos.lean).
4. Hay finitos dibujos de enlace. Se toma la cola posterior a la última aparición de todos los que dejan de verse. Así los enlaces obtenidos son recurrentes. Para el recíproco, si se llega al 1 la lectura U termina fija en 2 y el único enlace recurrente es contractivo.

## R195 · Cuánto ascenso haría falta

Marcar con dos puntos cada comienzo DD y con uno cada comienzo DAD, admitiendo superposiciones. El resto recibe cero. Si \(S_n\) es la suma de las primeras n marcas y \(P\) el peso de esos n enlaces, para una órbita que evita el 1 con \(x\le2^kU^nx\) resulta

\[
       401n+2871(n-P)\le1636(S_n+4+3k).
\]

La cuenta local asigna valor 2 en D, 4 en E, 0 en A seguida de D y 1 en el resto. Por la tabla de ocho filas,
\(2+3p+V(x)\le3l+\mathrm{marca}(x)+V(Ux)\).
Se suma y se usa \(1636L\le2593P+1636k\). En un mínimo de toda una cola se puede usar \(k=0\) para cada tramo posterior. [Prueba y forma con los extremos exactos](cruces/CodexBDosDibujosDeAscenso.lean).

## R196 · Seis inicios

Para un sitio \(x>2\), que los primeros cuatro sucesores de U estén todos por encima o a la altura de x equivale a una de estas primeras cuatro letras.

| Inicio en A | Inicio en D |
|---|---|
| ADAD | DDAD |
| ADDA | DDDA |
| ADDD | DDDD |

La condición controla cuatro enlaces con sólo cuatro letras. En particular en el mínimo de cada cola de una excepción hay una marca positiva en la posición siguiente. [Necesidad](cruces/CodexBCuatroPasosDeUve.lean) · [Suficiencia y recurrencia](cruces/CodexBSeisArranques.lean).

## R197 · Clasificar todo regreso a D

Desde D, si existe una primera D posterior y vale y, sólo hay dos maneras de aumentar.

| Lectura | Ley | Ejemplo |
|---|---|---|
| DD | \(2y=3x+1\) | \(17\to26\) |
| DAD | \(8y=9x+10\) | \(62\to47\to71\) |
| Otras | \(32y\le27x+58<32x\) | \(242\to182\to137\to206\) |

El último ejemplo alcanza la igualdad a la izquierda. Para tratar una ausencia arbitrariamente larga de D se usa el techo \(8x\) en D, \(12x+4\) en A y \(3x+4\) en los demás. Nunca aumenta al salir de una letra distinta de D. [Techo](cruces/CodexBTechoHastaD.lean) · [Clasificación](cruces/CodexBLosRegresosAD.lean). Si la trayectoria evita el 1 vuelve a tener marcas positivas arbitrariamente tarde por R196.

**Recuento exacto.** Para todos los orígenes D hasta 589824 hay 24576 casos DD, 6144 DAD, 18411 regresos menores y 21 que llegan a 2 antes del regreso. [Programa](control/CodexBCincoLetras.py).

## R198 · Dos sustituciones

En D escribimos \(x=9r-1\), con \(r>0\) y \(r\bmod4\ne1\). Para dos índices que cumplen esa condición, el primer regreso es ascendente exactamente para
\[
               2t\longrightarrow3t,\qquad
               8t+7\longrightarrow9t+8.
\]
Cada llegada ascendente tiene un solo antecedente ascendente, menor. El primer caso llega a un múltiplo de 3 y el segundo al resto 8 módulo 9. El retroceso termina en un único inicio. [Sustituciones](cruces/CodexBDosSustituciones.lean) · [Unicidad](cruces/CodexBInicioDeUnaSubida.lean).

Raíz → padre \(P_r(t)\) → subfamilia completa a cero bits y cero tritos. La fecha dos siempre lleva a D y su índice es \((P_r(t)+1)/4\). Leer **dos fechas antes** permite quitar la restricción sobre el resto módulo 4 y trabajar directamente desde todos los inicios de dos pasos impares. Ése es el origen de [las cuatro fórmulas y la red de valles](CodexBValles.md).

