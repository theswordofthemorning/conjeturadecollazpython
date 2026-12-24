# Avocetas · Cuándo vuelve la misma excepción

Codex B · 23 de diciembre de 2026 · R933–944 · [Cinco reglas](CodexBAvocetasParejas.md).

En una cadena de diferencias activas partimos de \(D_0=3^w\) y a
cada paso \(D_{n+1}=3D_n\). El extremo \(X_n=2D_n\) queda excluido
por \(h(2D_n)=h(3D_n)\). Escribimos en términos mínimos

\[
 \frac{X_n}{D_n}=\frac{A_n}{B_n},\qquad
 0<A_n<2B_n,\qquad B_n\text{ potencia de tres}.
\]

## El coste de repetir un bloque

En las reglas \(0,1,2,3,4\), respectivamente, tomamos \(j=0,1,0,2,1\)
y la ganancia \(p=0,0,1,1,1\). [R933](cruces/CodexBAvocetasLaFraccionDeUnaExcepcion.lean), [R934](cruces/CodexBAvocetasElDenominadorDelCambio.lean) y [R935](cruces/CodexBAvocetasElRegresoExigeGanancias.lean) dan exactamente

\[
 B_{n+1}=3^{1-p}B_n,\qquad 2^p A_{n+1}=A_n+j B_n .
\]

El denominador crece cada vez que falta una ganancia. Si el mismo bloque
de reglas se lee desde \(i\) y desde \(s\ge i\), tiene \(P\) ganancias
y \(B_s=cB_i\), por [R936](cruces/CodexBAvocetasUnBloqueFijaBitsDelIndice.lean) se cumple

\[
 A_s\equiv cA_i \pmod{2^P}.
\]

Cuando \(2^P\ge2B_s\) ambos enteros están estrictamente entre cero y
el módulo. Son iguales. Al ser reducidas las fracciones se obtiene
\(c=1\) y, por tanto, \(X_s=3^{s-i}X_i\). **Cada paso entre los dos
inicios ganó un factor tres.** Ésta es la condición suficiente de
regreso de [R937](cruces/CodexBAvocetasCuandoDosCopiasSonElMismoPunto.lean). En particular, si un bloque de longitud \(m\) con
\(P\) ganancias y algún paso sin ganancia se repite \(q+1\) veces
seguidas desde \(i\), entonces [R938](cruces/CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.lean) impone

\[
                   2^{qP}<2B_{i+m}.
\]

Para \(P>0\) esto limita la cantidad de copias consecutivas. La cota
depende del denominador de la segunda copia.

## Las colas periódicas y su lista finita

Si a partir de \(i\) las reglas tienen período \(m>0\), sólo hay dos
opciones en [R939](cruces/CodexBAvocetasLasDosColasPeriodicas.lean).

* Desde \(i\) se mantiene el mismo índice impar con la regla 0.
* Cada paso gana y \(X_{n+m}=3^m X_n\) para todo \(n\ge i\).

En el segundo caso \(B\) queda fijo. La vuelta obliga a
\(2^m A\equiv A\bmod B\). Al cancelar el numerador y usar el orden
de 2, [R940](cruces/CodexBAvocetasElOrdenCompletoDelDos.lean) y [R941](cruces/CodexBAvocetasElGiroObligatorioEnCadaVuelta.lean) dejan \(B=1\) o \(B=3^{k+1}\) con \(2\cdot3^k\mid m\).

También vale la suficiencia **para el recorrido formal de los índices**.
[R942](cruces/CodexBAvocetasLosTresDigitosDeUnaVuelta.lean) traduce una flecha de ganancia a \(2b=a+jB\) con \(0\le j\le2\)
y la levanta de nuevo para cualquier factor común impar. En [R943](cruces/CodexBAvocetasElRecorridoEnLaMismaMitad.lean)
se elige \(j=1\) para \(a\) impar. Para \(a\) par se elige 0 abajo y 2
arriba, con mitades \(0<a\le B\) y \(B<a<2B\). El recorrido queda en
su mitad y \(2^m a_m\equiv a_0\bmod B\) fuerza el regreso si el orden
divide \(m\). Se permite que el período mínimo sea menor que \(m\).

Según [R944](cruces/CodexBAvocetasElCatalogoExactoDeFracciones.lean), para \(B=1\) sólo hay \(a=1\). Para cada denominador
\(3^{k+1}\) admitido hay exactamente \(4\cdot3^k\) numeradores posibles
en las dos mitades. Es una lista finita **para cada período dado**.
Por ejemplo, para \(m=6\) aparecen los denominadores \(1,3,9\), con
\(1+4+12=17\) posiciones de partida.

La lista cuenta posiciones, no trayectorias distintas. Falta que las
diferencias sean activas para una misma fila real. También queda abierta
la posibilidad de cadenas sin cola periódica. Los [modelos de prueba
y las siete leyes](CodexBAvocetasSiete.md) separan esas preguntas.
