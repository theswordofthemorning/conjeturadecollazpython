# Avocetas · Qué decide la prueba finita para un reloj rival fijo

Codex B · [El examen de la guía](CodexBAvocetasRelojDelRival.md)
· [La progresión difícil](CodexBAvocetasDosSentidos.md)
· [Medición a dos millones de distancias](CodexBAvocetasFasesPorDistancia.md).

Se usa \(T(x)=x/2\) si \(x\) es par y \(T(x)=(3x+1)/2\) si es impar,
en naturales. \(w_i\) cuenta impares antes de la fecha \(i\).
\(I_i=2^i/3^{w_i}\) y \(m_i=\lceil i\log_3 2\rceil\).
Una guía de largo \(d\) tiene \(w_i=m_i\) hasta \(i=d\) incluido.
Un máximo de largo \(d\) es esa guía con un impar en la fecha \(d\),
es decir, un paso más. Un encuentro en el rectángulo \(D,H\) significa
que algún \(x<n\) tiene \(T^k x=T^e n\) con \(e\le D,\ k\le H\).

## Seis afirmaciones equivalentes

Fijar el mismo \(H\) en todas. El plazo propio, cuando se elige,
puede depender de \(H\).

1. Hay un caso de distancia cuatro módulo seis con largo \(L<H\).
   Se explicita el examen finito al final.
2. Existe una guía y un encuentro en su destino de fecha \(d\)
   con \(k\le H\) y \(k\le d\).
3. Para algún \(D\) hay **un** encuentro en el rectángulo \(D,H\)
   desde un origen que supera `borde H`, sigue la guía hasta \(D\)
   y admite el perfil inverso hasta \(H+1\).
4. En algún largo \(d\) se cubren todos los máximos por encima de
   una cota de origen elegida, con rectángulo \(d,H\).
5. En algún largo \(d\) se cubren todas las guías de origen mayor
   que uno, con rectángulo \(d,H\).
6. Para cada entero \(b\ge1\) hay \(D,M\) tales que todo origen
   \(n>1\) con \(d\ge M\), pendientes al menos uno en las fechas
   de 0 a \(d+1\) y [pérdida](CodexBAvocetasCosteExtremo.md)
   a lo sumo \(b/9\) en el tramo de \(d+2\) pasos tiene un encuentro
   en el rectángulo \(D,H\). Ni \(D\) ni \(M\) dependen de \(n,d\).

El caso 6 es `Plazos H`. [R1925](cruces/CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.lean) da \(1\iff2\), [R1939](cruces/CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.lean) da \(1\iff6\)
y [R1942](cruces/CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente.lean) compara 3, 4 y 5 con 6. Existir algún \(H\) así equivale por
[R1939](cruces/CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.lean) a la existencia de [un atajo inverso](CodexBAvocetasRamaInversa.md),
sin afirmar que los primeros horizontes coincidan.

## Las dos direcciones

Si hay un caso positivo, [R1936](cruces/CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.lean) necesita sólo \(L+3\) posiciones
seguidas de pesos mínimos, con la fase adecuada. Por [R1937](cruces/CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios.lean) basta
un bloque de \(B\) posiciones mínimas para encontrar esa fase. El
argumento de [R1889](cruces/CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.lean) deja al menos un bloque intacto entre \(2b+1\)
bloques consecutivos. [R1938](cruces/CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.lean) usa
\(D=\max(H,(2b+1)B)\) y toma \(M\) tan grande que el origen supere
el borde de \(D\) por [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean). Se obtiene la reunión real vía [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean).

Para la vuelta, si el examen es negativo, [R1935](cruces/CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.lean) produce la
progresión sin encuentro. En [R1940](cruces/CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.lean) se elige también la paridad
siguiente dando, si hace falta, un paso en esa progresión.
Queda **para cada largo** una excepción de pérdida cero y de tamaño
arbitrariamente alto. Así [R1941](cruces/CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.lean) excluye la cobertura incluso en
la condición 4. El plazo rival acotado es esencial.

## El examen exacto

[R1943](cruces/CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita.lean) pide probar los enteros

\[
  0\le L<H,\quad 0\le j\le\lfloor3L/8\rfloor,\quad
  0\le z<2^L,\quad 0\le i\le L .
\]

Exigir \(j\equiv4\bmod6\). Tomar \(\alpha=I_i(z)\) y pedir
\(1\le\alpha<3/2\). En cada \(0\le t\le L\) se exige
\(I_t(z)\le\alpha<3I_t(z)\) y \(w_t(z)\le w_t(z+j)\).
Al final se exige igual visita e igual peso. Basta un caso para
responder sí. No hay que examinar orígenes arbitrariamente altos
ni hacer una suposición sobre el plazo propio. La enumeración
exponencial de restos se evita [compartiendo prefijos](CodexBAvocetasFasesPorDistancia.md).

El resultado de los dos programas es negativo para todo
\(H\le32\,000\,011\). La enumeración es externa a Lean. La equivalencia
y el paso condicional a las excepciones de pérdida cero se comprobaron
en Lean. Sigue sin saberse si hay algún \(H\) que dé una respuesta
positiva. Las seis condiciones se refieren a los plazos de esta
familia, no a una solución de Collatz ni a la cobertura de columnas
de [R653](cruces/CodexBAvocetasCobertura.lean).
