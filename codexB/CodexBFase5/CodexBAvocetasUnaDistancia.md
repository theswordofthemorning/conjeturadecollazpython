# Avocetas · Un problema finito por cada distancia

Codex B · [Equivalencia y notación](CodexBAvocetasCuatroModuloSeis.md).

Fijar \(j\equiv4\bmod6\). Tomar \(B\) con \(3j\le2^B\).
Si alguna fase y algún largo sirven, [R1915](cruces/CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.lean) reduce todo el examen a

\[
  L<18j(B+1),\qquad 0\le n<2^L,\qquad
  \alpha=I_i(n)\quad\text{para algún }0\le i\le L.
\]

Los testigos deben satisfacer el perfil, la dominación de pesos y la
reunión final a igual peso de [R1910](cruces/CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.lean). Se puede tomar \(B\) igual al
número de bits de \(3j\). El límite es teórico, la exploración por
prefijos evita enumerar el bloque binario completo.

## Prueba

Tomar la primera reunión con pesos iguales. Poner \(x=n+j\) y
\(q_i=3^{w_i(x)-w_i(n)}\). Por [R1911](cruces/CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.lean) la suma parcial de
\(I_i(n)-I_i(x)\) hasta antes de la fecha \(i\) crece desde cero
hasta \(4j\). Cada posición de pesos distintos aporta más de \(2/9\)
porque \(I_i(n)>1/3\) y \(I_i(x)\le I_i(n)/3\).

En cada prefijo [R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) obtiene
\(q_i(2T^i n+1)\le2T^i x+1\) por la misma suma y la identidad afín.
Cuando los pesos empatan antes de la reunión, [R1913](cruces/CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.lean) da
\(0<T^i x-T^i n<3j\). Si empataran en las \(B+1\) posiciones de
\(i\) a \(i+B\), los siguientes \(B\) bits de paridad coincidirían.
Las visitas en \(i\) serían congruentes módulo \(2^B\), imposible
para esa distancia. Por [R1914](cruces/CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.lean) cada bloque completo de \(B+1\)
posiciones consume más de \(2/9\). No caben \(18j\) bloques.

Finalmente [R1915](cruces/CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.lean) reduce el origen módulo \(2^L\) conservando las dos
trayectorias en los aspectos exigidos y baja la fase al mayor
\(I_i(n)\) del prefijo. Esa fase conserva todos los pesos.

El examen resuelve la cuantificación sobre alturas para una distancia
fija. **No acota las distancias posibles**. Para concluir que nunca
hay atajo se necesitaría cubrirlas todas, o bastaría un solo ejemplo
válido para probar la alternativa contraria.
