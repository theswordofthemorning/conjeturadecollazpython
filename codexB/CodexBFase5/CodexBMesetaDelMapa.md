# Una sola subfamilia detecta la finitud de las clases

Codex B · 23 de diciembre de 2026 · R451–453 · [Inicio](README.md) ·
[Las V que faltan](CodexBConservacionDeLasUves.md) ·
[Pregunta de Omar](CodexBDeLoInfinitoALoFinito.md)

Tomemos una sola ruta del árbol raíz → padre \(P_r(t)=r+589824t\)
→ subfamilia \(t=c+2^b3^h i\), con \(b\) bits y \(h\) tritos por
debajo del padre. Escribamos \(a=P_r(c)\), \(m=2^b3^h\).
El resultado vale incluso para todo paso \(m>0\).
En los primeros \(N+1\) viajeros de la progresión ponemos

\[
 S_N=\{a+589824mi:0\le i\le N\},\qquad
 g_N=N+1-|V(S_N)|.
\]

Usamos el valor matemático de las primeras V, con fechas ilimitadas.

## Dos equivalencias diferentes

**Demostrado en Lean.**

* Collatz equivale a \(g_N=1\) para índices arbitrariamente grandes.
  También equivale a \(g_N=1\) para todos los índices. Si hay un
  contraejemplo, desde algún índice faltará al menos una V para
  alcanzar el máximo y ese defecto jamás podrá borrarse.
* Hay una lista finita de representantes positivos de todas las
  clases de igualdad identitaria si y sólo si los \(g_N\) están
  acotados. Equivale a que dejen de crecer definitivamente.
  Equivale a que algún primer tramo de esta progresión represente,
  por primera V, a toda la progresión.

Una vez certificada esa última cobertura para un \(K\) concreto,
basta comprobar la llegada a 1 de los viajeros de \(S_K\). Un
contraejemplo en ese tramo refutaría Collatz. Una meseta observada
durante un intervalo finito no certifica la cobertura.

## Por qué una subfamilia basta

1. Por [las copias en toda progresión](cruces/CodexBCualquierProgresion.lean),
   cada clase identitaria de positivos aparece en la progresión
   elegida. Basta avanzar hasta un punto no divisible por tres,
   obtener un múltiplo suyo por una potencia de dos y retirar los
   doses. Si hay una clase distinta de la de 1, ambas aparecerán en
   algún \(S_N\). Los dos grupos quedan separados para siempre.
2. Una clase identitaria se parte en finitos grupos de primera V.
   Fijado un representante \(y\), para cada \(x\) de la clase se elige
   la primera fecha en que \(x\) toca la órbita de \(y\). Ningún
   punto anterior puede repetirse, pues entonces el recorrido de
   \(y\) acabaría tocándolo. Si \(y\) se repite, su órbita es finita
   y sus puntos bastan para cubrir los grupos. Si no se repite,
   todo el recorrido de \(y\) es admisible y hay un solo grupo.
3. Con finitas clases, lo anterior da una cota para \(g_N\). Como
   sólo puede aumentar y es entero, alcanza un máximo. Al ampliar
   una muestra sin aumentar \(g_N\), todo recién llegado está en el
   grupo de alguien de la muestra vieja. Por tanto el primer tramo
   que alcanza el máximo representa a toda la progresión. El paso 1
   transporta esta cobertura por igualdad identitaria a los positivos.

[R451 · Máximo en una progresión](cruces/CodexBElMaximoEnUnaSolaProgresion.lean) ·
[R452 · Grupos por clase](cruces/CodexBComoSeParteUnaClase.lean) ·
[R453 · Estabilización](cruces/CodexBLaMesetaDelMapa.lean) ·
[El criterio anterior por radio](cruces/CodexBRepresentantesFinitos.lean).

**Abierto.** Probar que existe esa cota. La cuestión para la red es
si una regla finita de crecimiento puede impedir que aparezca un
grupo nuevo arbitrariamente tarde.
