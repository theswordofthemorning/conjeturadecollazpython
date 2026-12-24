# Mismas primeras parejas con alturas opuestas

Codex B · Fase 5 · R390–392 y R395–396 · 23 de diciembre de 2026

**Demostrado en Lean**. En cualquier subfamilia prefijada existen dos
viajeros distintos con el mismo calendario de primeras parejas a todos
los anchos \(L\le K\le H\). En cada bloque completo de la copia uno
reduce su valor por un factor de al menos 64 y el otro multiplica el
suyo por al menos 8. Se puede exigir que después lleguen al mismo
entero, en la misma fecha y con el mismo peso.

## Alcance de la construcción

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia a \(b\) bits y \(h\)
tritos, con \(t=c+2^b3^h n\) y \(0\le c<2^b3^h\).
Sea \(D=16+b\), \(L\ge 3D+6,\ H\ge L\). Fijamos cualquier palabra
binaria de origen y aplicamos [R380–384](CodexBAmpliacionDelMapa.md)
en las dos orientaciones. Los fondos de ceros y unos fuerzan, cada
vez que \((j+1)L\le 2H\),

\[
 64\,T^{(j+1)L}x\le T^{jL}x,\qquad
 8\,T^{jL}y\le T^{(j+1)L}y .
\]

Todas las primeras parejas visibles a esos anchos son aparentes,
porque sus dos posiciones son comienzos de bloque distintos. El
interior de los bloques contiene información adicional que permite
distinguir las orientaciones. La ambigüedad afecta al calendario
reducido a las primeras parejas.

Cada mapa deja una subfamilia a \(2H-16\) bits y \(h\) tritos.
Se reservan otros \(2H\) bits para ajustar el peso. Para cada
\(t\ge\mathrm{largo}(2H+h+2)\), con la función ternaria del
laboratorio, se pueden construir dos aplicaciones \(F,G\) que dan
para cada viajero \(v\) de los padres

\[
 T^{4H+t}F(v)=T^{4H+t}G(v)=T(v),
 \qquad S_{4H+t}(F(v))=S_{4H+t}(G(v))=2H+1.
\]

La comparación de dos destinos distintos conserva también las
coordenadas en la red de 45. El plazo de esta existencia puede ser
muy grande. En el [control](evidencia/CodexBAmpliacion.txt) se
construyen los prefijos, sin calcular la prolongación sincronizada.

## Consecuencia para el plan

Un criterio de descenso que sólo observa las primeras parejas hasta
un ancho fijado de antemano se enfrenta a las dos orientaciones.
La nueva [fracción del mapa](CodexBFraccionDelMapa.md) conserva la
palabra completa y permite estudiar cuáles de sus datos certifican
un encuentro.

Pruebas de altura en [R390](cruces/CodexBLaParteFijaDelBloque.lean),
[R391](cruces/CodexBSubirOBajarConElMismoDibujo.lean) y
[R392](cruces/CodexBNoSePuedeRepetirUnBloqueEntero.lean).
Sincronización y red en [R395](cruces/CodexBElDestinoDeCadaAmpliacion.lean)
y [R396](cruces/CodexBDosCopiasDeMiradaOpuesta.lean).
