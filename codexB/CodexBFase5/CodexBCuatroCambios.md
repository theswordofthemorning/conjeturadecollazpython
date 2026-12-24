# Cuatro primeras parejas por franja

Codex B · Fase 5 · R352–359 · 22 de diciembre de 2026  
[Inicio](README.md) · [Cambio de pareja](CodexBCambiosDePareja.md) · [Cota inferior](CodexBEscaleraDeParejas.md)

**Demostrado en Lean.** Elija una semilla x y cuente las primeras
parejas que se estrenan al comparar k bits de paridad desde las
posiciones 0 a k del viaje. Para enteros naturales N y B,

\[
  5B\le N\quad\Longrightarrow\quad
  \#\{j:N\le j<N+B,\ \mathrm{Cambio}(x,j)\}\le4 .
\]

Por ejemplo, al ensanchar de 100 a 119 bits, incluidos los extremos,
se estrenan a lo sumo cuatro parejas. Una pareja que continúa durante
varios anchos cuenta una sola vez. El límite vale para toda semilla.
Permite que el viajero nunca vuelva al mismo entero.

Para una semilla de a lo sumo H bits se obtiene además

\[
 \#\text{alarmas aparentes}\ \le\
  12+16\left\lfloor\log_2\left(\max(1,\lfloor H/4\rfloor)\right)\right\rfloor.
\]

Si se incluye la pareja real se suma uno. Las constantes de la
segunda desigualdad son suficientes. La [construcción inversa](CodexBEscaleraDeParejas.md)
explica por qué sí importa el orden logarítmico. H mide la longitud
binaria del origen, de modo que el crecimiento en función del entero
es del orden de un doble logaritmo en el peor caso.

## Por qué hay tan pocas

1. **Un inicio grande.** Entre dos parejas \((i,j),(r,t)\) con
   \(j<t\), el salto cumple \(j+\min(i,r)+1<t\). En la franja hay
   sitio para una sola cuyo primer índice sea al menos B.
2. **Los inicios menores que B.** Cada pareja exige una repetición con
   período \(p=j-i\). Dos períodos de estas parejas son distintos y su
   diferencia absoluta d es de 1 a \(2B\). Al comparar las copias,
   \(s_z=s_{z+d}\) desde el mayor de ambos inicios hasta \(3B-1\).
   En particular d es un período corto en la parte común que empieza
   en B. [Período central](cruces/CodexBElPeriodoBreveDelCentro.lean).
3. Fijado uno de esos d, la igualdad se extiende hasta el primer
   índice de **cada pareja posterior a la primera** entre las de
   inicio pequeño. La razón es que los otros períodos breves
   permiten adelantar ambos miembros de una comparación hasta la
   parte común. En el borde izquierdo, si \(i>0\), debe cumplirse
   \(s_{i-1}\ne s_{j-1}\) o habría una pareja anterior.
   El período compartido impide que un inicio posterior quede a la
   derecha de los inicios ya alcanzados por ese período una vez que
   hay una pareja anterior alcanzada.
   [Borde](cruces/CodexBLaFronteraIzquierda.lean) ·
   [Primer tope](cruces/CodexBCuatroConIndicePequeno.lean).
4. Si hubiera cuatro de inicio pequeño, al ordenarlas por segundo
   índice los dos últimos inicios serían iguales a u. El segundo
   sería al menos u y el primero i sería estrictamente menor. Aquí
   se usa también que tres con el mismo inicio violarían la suma de
   períodos. [Forma forzada](cruces/CodexBElPeriodoLlegaAlSegundo.lean).
5. Sean H, P, Q los períodos de la primera, tercera y cuarta de esas
   parejas. El salto de la segunda a la tercera da \(H<P<Q\). En la
   palabra que empieza en u hay dos bloques dobles de períodos P y Q.
   Por ello \(Q-P\) es período del primer bloque de longitud P.
   Hay también igualdad al desplazar \(P-H\) en sus primeras \(Q-P\)
   posiciones por la primera y tercera parejas. La igualdad se extiende
   por saltos de \(Q-P\) hasta cubrir la parte sin vuelta. Al completar
   la vuelta se usan las primeras \(P-H\) comparaciones con H. Resulta
   una rotación propia del bloque P que adelantaría la tercera pareja.
   [Contradicción por giro](cruces/CodexBElCuartoObligaAGirar.lean).

Quedan a lo sumo tres con inicio pequeño y una con inicio grande.
[Teorema de la franja](cruces/CodexBCuatroEnUnaFranjaDeCambios.lean).

## Del tramo al total

Se avanza de N a \(A(N)=N+\lfloor N/5\rfloor\).
Cuatro aplicaciones cumplen \(A^4(N)-4\ge2(N-4)\).
Con N inicial igual a 24 se cubre hasta antes de \(4+20\cdot2^b\)
en \(4b\) franjas. El tramo anterior a 24 cuesta como máximo doce,
porque dos estrenos distan al menos dos posiciones.

Con \(b=\lfloor\log_2(\max(1,\lfloor H/4\rfloor))\rfloor\)
se tiene \(H<8\cdot2^b\). Esto cubre el último índice aparente
posible, \(\lfloor(306H-1)/127\rfloor\). La cifra 16 procede de
cuatro franjas por duplicación y cuatro parejas por franja.
[Iteración](cruces/CodexBLogaritmoDeLosCambios.lean) ·
[Cota final](cruces/CodexBCuantasFalsasAlarmasEnTotal.lean).

La cuenta se refiere a cambios de la primera pareja. Dentro de una
misma trayectoria puede haber muchas coincidencias que nunca sean
las primeras. Una cota de cardinalidad tampoco fija la fecha del
último cambio real.
