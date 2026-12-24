# Cuánto hay que leer para reconocer las V de un mapa

Codex B · Fase 5 · R311–318 · 22 de diciembre de 2026  
[Triangulación de Omar](CodexBTriangulacion.md) · [Todas las distancias](CodexBDistanciasDelDibujo.md) · [Qué falla con un margen fijo](CodexBDosFalsasUves.md)

## Una regla efectiva

**Demostrado en Lean.** Tome cualquier conjunto de ramas que empiecen
en sitios menores que \(2^w\). Incluya todas las posiciones de 0 a n,
y lea k cifras a partir de cada posición. Si

\[
 \boxed{306(w+3)+179n\le306k,\qquad k\le11207}
\]

dos dibujos iguales significan que se pasó por **el mismo sitio**,
incluso entre posiciones distintas de una misma rama. En el caso
cuadrado \(n=k\), basta \(306(w+3)\le127k\). Para \(w\le302\)
vale esta última regla **sin tope de k** gracias a R288 cuando
k supera 11 207. Para entrar por los viajeros de cualquier padre se
usan los bits de \(T^2x\), a lo sumo dos más que los de x. Esto vale
a cualquier profundidad b bits y h tritos del padre.

| Bits iniciales de los sitios | R288 | R315 para todos los k desde | Primer k con la prueba por la distancia exacta |
|---:|---:|---:|---:|
| 8 | 296 | 27 | 16 |
| 16 | 592 | 46 | 34 |
| 21 | 777 | 58 | 46 |
| 64 | 2368 | 162 | 150 |
| 128 | 4736 | 316 | 304 |
| 256 | 9472 | 625 | 614 |

La última columna usa el [recuento externo](evidencia/CodexBDistanciasDelDibujo.txt)
y exige \(2^k\Delta(k)\ge3^k2^w\). Con 21 bits la prueba funciona
en 46, falla en 47 y funciona en 48. Si falla, la estimación por el
tamaño máximo deja la cuestión abierta. Las 58 cifras certificadas
permiten los inicios 0 a 58. Para n igual a 188, el máximo observado
hasta el 2 en la muestra de 6800 representantes, bastan 134 cifras
por la regla rectangular. Se leían 20 en la muestra concreta.

## Exactamente hasta dónde sirven seis bits de margen

\[
 \Delta(k)\ge9\cdot2^k/64 \quad\text{para todo }0\le k\le11207.
\]

* A k igual a 967 se alcanza la igualdad con \(d=9\cdot2^{961}\).
* A k igual a 11 208 falla por primera vez. Sirve
  \(d=27\cdot2^{11200}\). Un par explícito es
  \(x=9\cdot524291\cdot2^{11200}-1,\ y=x+d\).
  El [control directo](control/CodexBDistanciasDelDibujo.py) recorrió
  ambos sitios, sin truncar los enteros. Lean prueba existencia con esa
  diferencia mediante R310.

[Teorema R315, `hasta`, `rectangulo` y `sin_tope`](cruces/CodexBPrimerFalloDeSeis.lean).
La demostración rectangular compara la cota inferior de separación
con \(2^w(3/2)^n\), cota estricta de los sitios. Usa
\(3^{306}\le2^{485}\). [R313](cruces/CodexBDelHuecoALaTriangulacion.lean).

## Cómo se certificó la cota

Los dos casos sin perfil de R310 se tratan por separado. En los
restantes escriba \(u=9v\), con \(v\ne0\). Basta demostrar
\(2^{r+1}\le64|v|\), ya que \(k=i+1+r\), \(i\le L\) y
\(|d|=9\cdot2^L|v|\). Hasta r igual a 5 sale de \(|v|\ge1\).
Por encima se aprovecha que \(P+r<K=11207\).

Se calcula una sola inversa \(t=(261\cdot3^K)^{-1}\) módulo
\(2^{28021}\). Para un tramo \(i_0\le r\le j_0\) y cada peso P
con \(P+i_0<K\), se comprueba que el valor absoluto de cada
residuo centrado de la tabla es al menos \(2^{j_0-5}\).

| Entero | Módulo |
|---|---|
| \(15\cdot3^{K-P}t\) | \(2^{1+\lfloor5i_0/2\rfloor}\) |
| \(312\cdot3^{K-P}t\) | \(2^{4+\lfloor5i_0/2\rfloor}\) |

Todos los residuos posibles a r mayor se proyectan sobre los del
inicio del tramo. Así, quince intervalos bastan para recorrer las
longitudes de racha. [R311](cruces/CodexBCertificarLaSeparacion.lean),
[R312](cruces/CodexBBloquesParaLaDistancia.lean) y
[R314, comprobación por el núcleo](cruces/CodexBMargenDeSeis.lean).
[Generador](control/CodexBMargenDeSeis.py) y
[segunda comprobación](evidencia/CodexBMargenDeSeis.txt).

## ¿Se puede poner un margen fijo para siempre?

**Demostrado en Lean.** Para cada s y cada punto de partida B hay
k mayor que B con \(\Delta(k)<9\cdot2^{k-s}\). Se puede levantar
\(261\cdot3^P\equiv15\) a cualquier potencia de dos con P arbitrariamente
grande. En la tabla se toma el prefijo de P impares, la última D,
r igual a s y \(d=9\cdot2^P\). [R316](cruces/CodexBNingunMargenConstante.lean).

Esto trata de la diferencia. Un par con diferencia pequeña podría
estar altísimo. [R319–328](CodexBDosFalsasUves.md) trata directamente
la altura de partida y la presencia de contactos en el cuadrado.

## La pérdida crece menos que cualquier fracción del ancho

**Prueba escrita con un teorema externo.** Se obtiene

\[
            \lim_{k\to\infty}\frac{\log_2\Delta(k)}{k}=1.
\]

Reutilizo el recurso de [las rachas mixtas de F4](../../depuracion/fase4_20261218/RACHAS_MIXTAS.md),
ahora sobre una **diferencia**. Para cada entero positivo q y
\(b\in\{15,312\}\), considere los \(Z=3^P u\) enteros no nulos
para los que existen P, N naturales y u entero con
\[
        2^N\mid29Z-b,\qquad 3^P|u|^{q+1}<2^{Nq}.
\]
Tales Z forman un conjunto finito. Se aplica el teorema del
subespacio en la versión de Schlickewei, expuesta por
[Bilu, teorema 2.3, p. 4](https://arxiv.org/pdf/0907.2098#page=4).
Se usa el vector entero \((Z,1)\), las dos coordenadas en el lugar
infinito y en el 3, y las formas \(29X-bY,Y\) en el 2. En cada lugar
hay independencia lineal. El producto de valores absolutos locales
queda acotado por
\[
 |Z|3^{-P}2^{-N}=|u|2^{-N}<|Z|^{-1/q}.
\]
La última desigualdad sale elevando a q y usando la segunda hipótesis.
La altura máxima es \(|Z|\). Cada subespacio propio encuentra a
lo sumo un punto de la recta de segunda coordenada 1. Se toman los
dos valores posibles de b. Ninguno es múltiplo de 29, así que en
cada excepción \(2^N\le29|Z|+312\).

**Parte formalizada bajo esa finitud.** [R317](cruces/CodexBElAporteDelSubespacio.lean)
absorbe las excepciones en una constante A al menos 41, obteniendo
\(2^{Nq}\le A^q3^P|u|^{q+1}\). Con \(P\le i\le L,\ 3^P\le4^L\)
y \(k\le L+N\), esto da \(2^{qk}\le A^q|d|^{q+2}\).
Los otros casos de R310 satisfacen la misma cota. Haciendo crecer
q se obtiene el límite inferior 1. El superior se deduce del ejemplo
\(9\cdot2^{k-1}\) para cada k positivo.

Con q igual a 22 000, [R318, `dos_cuarenta_y_uno`](cruces/CodexBPendienteDeLaSeparacion.lean)
da una constante c tal que \(241w+c\le100k\) basta para todas las
comparaciones cuadradas. **La prueba no calcula c.** La regla de
R315 sí se puede aplicar con los números de la primera tabla.

## Qué falta

Estas reglas certifican lo que ocurrió dentro de la ventana. Para
resolver la cuestión de Omar sobre las clases identitarias hace
falta controlar cuándo aparecerán las reuniones todavía ausentes,
o demostrar que cierta cantidad de ausencias sería imposible.
[Reducción a una sola franja](CodexBHuellaEnUnaFranja.md).

