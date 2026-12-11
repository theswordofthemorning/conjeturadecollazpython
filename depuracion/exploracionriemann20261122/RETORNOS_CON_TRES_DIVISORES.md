# Perdices. Retornos que reúnen los tres divisores en una sola trayectoria

La [regla de la diferencia](DIVISORES_DE_UNA_DIFERENCIA.md) proporciona tres divisores coprimos cuando coinciden el pasado, el futuro y un factor del tramo intermedio. Aquí se pueden **forzar simultáneamente** dentro de cualquier hipotética órbita positiva inyectiva. En una fuga de altura polinómica se reúnen además en retornos cercanos. Se cuentan fechas de una sola semilla con el atajo T.

**Ejemplo.** Desde 2 182 171, las fechas 2 y 86 dan 4 909 886 y 4 920 182. En ambas visitas los dos pasos anteriores fueron impares. Comparten las siguientes tres paridades. En los 84 pasos intermedios hubo 53 impares. El factor de cancelación de la ventana es mcd(3⁵³−2⁸⁴,10 296)=11. La diferencia es 10 296=8·9·11·13, menos de una parte en 76 de la menor altura.

## La etiqueta que fuerza el factor intermedio

Fije un módulo d≥2 coprimo con 6 y longitudes enteras a≥1 y r≥0. Escriba Sᵢ para el número de salidas impares antes de i. En cada fecha registre su palabra de las a paridades anteriores, xᵢ mod 2ʳ, xᵢ mod d y el elemento invertible cᵢ=2ⁱ3^(−Sᵢ) mod d. Hay a lo sumo 2^(a+r)d² etiquetas. Para un par del mismo tipo en i<j, escriba h=j−i, q=Sⱼ−Sᵢ y D=|xⱼ−xᵢ|. Cancelar los dos relojes da 2ʰ≡3ᑫ mod d. Como xⱼ≡xᵢ mod d, queda garantizado

    d | mcd(|2ʰ−3ᑫ|,D),          2ʳ·3ˢ·d | D,

con s el número de impares del pasado común. Los dos primeros factores vienen de la paridad futura y de la resta de las dos trayectorias pasadas. Cuando q>0 ese mcd es el factor de cancelación del punto periódico racional de la ventana. El módulo d puede prescribirse antes de ver la trayectoria.

**Sin hipótesis de altura.** En una órbita positiva inyectiva, para cada a,r,d anteriores, un conjunto de fechas de densidad temporal inferior al menos 1/32 tiene otra fecha posterior con la misma etiqueta, s≥3a/5 y

    a ≤ h ≤ 32 a·2^(a+r)d².

Para verlo, Pandas da un producto corrector acotado y x_M≥1. Por la identidad x_M=x₀3^(S_M)2^(−M)ρ_M se tiene liminf S_M/M≥p=log₃2. En las fechas de a a M, cada salida contribuye a a cómputos del pasado salvo por O(a²) términos de borde. La proporción inferior de fechas con s≥3a/5 es al menos (p−3/5)/(2/5)>1/16. A estas fechas añada i mod a a la etiqueta. Con L=a·2^(a+r)d² clases, en las primeras M fechas las esperas entre visitas consecutivas a cada clase suman a lo sumo M por clase. A lo sumo L+LM/H fechas carecen de sucesora en H pasos. Tomar H=32L deja la densidad anunciada. La coincidencia módulo a da h≥a, por lo que el pasado rico de j garantiza q>0. El argumento admite que las dos alturas estén lejos.

## Además, proximidad cuando la altura es polinómica

Tome Q→∞ por denominadores convergentes de log₃2, M=⌈Q²(ln Q)⁴⌉ y tramos inyectivos x₀,…,x_M con máximo U≤M^C para C fijo. Elija a=r=⌊(log₂ Q)/8⌋ y d=5^⌊a/log₂5⌋. Hay una franja [X,3X) con al menos cM/ln U fechas cuyo pasado contiene al menos 3a/5 impares, para alguna c>0 absoluta y Q suficientemente grande. En cualquier franja con ese orden de fechas, para una proporción de **esas fechas** que tiende a uno hay otra de la misma franja y etiqueta, con

    Q ≤ h ≤ ⌈Q^(3/2)(ln Q)³⌉,       4Q D ≤ min(xᵢ,xⱼ),
    2ʳ3ˢd | D,                       2ʳ3ˢd ≫ Q^((2+(3/5)log₂3)/8).

Aquí los factores 2ʳ, 3ˢ y d crecen los tres con Q. Se aplica, por ejemplo, a bloques tardíos de una fuga bajo una envolvente cuadrática. Para la prueba, en un tramo finito la suma de correcciones logarítmicas es O(ln M) por inyectividad. Como |ln(x_M/x₀)|≤ln U, resulta S_M=pM+O(ln M). El argumento de los pasados ricos pierde O(a²) en los bordes y se pueden quitar las últimas r fechas. Una de las O(ln U) franjas de la rejilla de razón tres contiene entonces el número anunciado.

En cada franja añada la etiqueta ⌊4Q(xᵢ−X)/X⌋. Hay a lo sumo 8Q·2^(a+r)d²≤8Q^(3/2) clases. Con H=⌈Q^(3/2)(ln Q)³⌉, las fechas que carecen de sucesora en H pasos son O(Q^(3/2)+M/(ln Q)³). El [reloj de retornos](RELOJ_RETORNOS_PRECISOS.md) limita a O(Q² ln Q) las fechas de todo el tramo que admiten cualquier retorno tan próximo en menos de Q pasos. Las dos pérdidas son o(M/ln U). Para las demás, h≥Q>a y la distancia recoge todo el producto. Como d>2ᵃ/5 y s≥3a/5, la potencia anunciada sigue al sustituir a.

La pregunta pendiente es si esos divisores pueden exceder la anchura disponible. Esta estimación fuerza un producto de orden al menos Q^0,368… mientras que las franjas con muchas visitas todavía pueden admitir diferencias mayores. En el otro extremo, D=1 obliga a K=s=0 y al factor intermedio uno cuando q>0. Para algunas clases sí se excluye esa distancia mediante sincronía, pues T³(8u+4)=T³(8u+5) con el mismo peso. Dos fechas distintas de una trayectoria inyectiva nunca tienen el mismo futuro sincronizado.

[Lean](ColorRetornos.lean) verifica la cancelación en el grupo de unidades, la clase de vecinos y el ejemplo de 84 pasos. La selección de fechas y los límites tienen prueba escrita. [Cotejo de parejas y evidencia](evidencia_color_retornos.txt) · [Verificador](cotejar_color_retornos.py).
