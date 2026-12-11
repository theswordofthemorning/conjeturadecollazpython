# Vicuñas. Un hueco de dos exponentes con probabilidad de orden inverso a la raíz

Considere m=8ᵇu−5. Con probabilidad de orden Θ(1/√b) en la progresión completa, los grupos de exponentes **b,b+1,b+4,b+5** visitan antes del primer descenso y **b+2,b+3** quedan fuera. Así puede faltar una pareja entera en el interior, incluso a dos unidades del exponente central y con el propio centro ya presente. Es un fenómeno microscópico compatible con el [llenado a escala √b](INTERVALO_DE_VISITANTES.md).

La misma disposición permite calcular el orden de todos los momentos negativos de la longitud Sₕ del [tramo estacionario](POSICION_EN_EL_INTERVALO.md) a un plazo fijo h. Para cada r>0,

    E[Sₕ^(−r)] ≍ᵣ h^(−min(r,1)/2).

En particular, P(Sₕ=2)=Θ(1/√h), aunque Sₕ tiende a infinito en probabilidad y típicamente es de orden √h. Los recíprocos √h/Sₕ tienen media acotada pero carecen de integrabilidad uniforme.

## El prefijo que deja la pareja en medio

Ponga v=9ᵇu; en el corte t=3b el candidato es v−5 y el grupo e=b+j está en 3^(−j)v−1 con peso relativo −j. Para b≥3 y 0≤j≤5 son enteros. Fije v≡909 módulo 2¹⁴. Tras otros catorce pasos, los grupos j=0,1,4,5 comparten exactamente sitio X y peso con el candidato. Los dos grupos j=2,3 comparten el sitio 3X−1 y llevan un impar más. La clase de v tiene densidad 2^(−14) para todo b; el residuo de X en las prolongaciones futuras es uniforme.

Para verificar todo el prefijo por enteros, tome v=3⁷·3911, que tiene el resto 909. El sitio X es 14096, con cuenta relativa tres; el sitio interior es 42287, con cuenta relativa cuatro. En todos los b≥3 el parámetro v es múltiplo de 3⁵. Si dos parámetros de esa forma difieren en 2¹⁴ veces un múltiplo de 3⁵, las palabras de los seis grupos y el candidato se conservan. A fecha catorce las pendientes de los exteriores se igualan a la del candidato, y la de los interiores es el triple. Esto prueba las identidades en toda la progresión aun si v no es múltiplo de 3⁷. La representación racional 3^(−j)v sólo se usa donde es entera. Desde b≥83, (9/8)ᵇ>2¹⁴ y el prefijo cabe antes del descenso en todos los representantes.

Sea Eᵦ el patrón de cuatro grupos visitantes y dos ausentes del enunciado, sin imponer restricciones al resto. En la clase indicada los cuatro ya visitaron; los dos interiores visitan simultáneamente si la pareja canónica (1,−1) se funde a tiempo. La comparación a cualquier reloj difiere de la equilibrada sólo en densidad cero para cada b. La probabilidad de que el paseo de cambios desde nivel uno evite cero durante n pasos es binom(n,⌊n/2⌋)/2ⁿ. Usando n=2b−14 y descontando una sola vez el [descenso tardío](CUENCAS_Y_VECINOS.md), obtenemos para b≥83 en la población binaria completa

    P(Eᵦ) ≥ 2^(−14) binom(2b−14,b−7)/2^(2b−14) − exp(−9b/400).

De aquí liminf √b P(Eᵦ)≥1/(2¹⁴√π). Para la cota superior, si b+1 visitó y b+2 no, esos grupos contiguos todavía no estaban fundidos en los ⌊b log₂(9/8)⌋ pasos garantizados después del corte. El fallo cuesta O(1/√b) por [Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md). Ambas cotas son independientes de un equivalente exacto.

Condicionando a v≡909 módulo 2¹⁴, el plazo típico es H=⌊b ln(9/8)/(ln 2−(ln 3)/2)⌋, con una ventana de ancho w=⌈b^(2/3)⌉ cuyo error es exponencial en b^(1/3), también después de condicionar al prefijo fijo. La probabilidad del patrón queda entre las supervivencias p_(1,−1)(H+w−14) y p_(1,−1)(H−w−15), salvo ese error. Si se usa el equivalente de Leen para ese estado, el coeficiente en √b es el suyo dividido por √(ln(9/8)/(ln 2−(ln 3)/2)). Desde (1,−1) el siguiente paso lleva con igual probabilidad a (2,−1) o (0,1), sin recompensa ni absorción en ese paso. El coeficiente del atajo en la fórmula puede escribirse como [2+f(2,−1)+f(0,1)]/√π, donde f es la [media total de salidas ya acotada en ambos estados](../revision20261209/COTAS_CAPACIDADES.md). Esta identificación del coeficiente es condicional.

## La transición en los momentos negativos

A plazo h≥14, en la misma clase, el tramo contiguo que contiene al índice j=2 consta de j=2,3 exactamente mientras el interior no se funda con X: j=1 y j=4 ya comparten el estado exterior. La [estacionariedad por traslación](POSICION_EN_EL_INTERVALO.md) hace que la ley de esa longitud, sin condicionar, sea la de Sₕ en el índice cero. Por tanto

    P(Sₕ=2) ≥ 2^(−14) p_(1,−1)(h−14).

La cota del paseo da orden al menos h^(−1/2). En el otro sentido, P(Sₕ=2)≤2 E[1/Sₕ]=2qₕ=O(h^(−1/2)). En particular E[√h/Sₕ; Sₕ=2] tiene límite inferior positivo, incluso cuando √h/2 supera cualquier umbral fijado de antemano. Esto da la falta de integrabilidad uniforme.

Para r≥1 se tiene Sₕ^(−r)≤Sₕ^(−1) y la contribución de Sₕ=2 ya da la cota inferior buscada. Para 0<r<1, la concavidad permite mayorar por (E[1/Sₕ])ʳ=O(h^(−r/2)). Por otra parte E[Sₕ]≤C√h: para que otro índice j pertenezca al tramo central, las dos cuentas binomiales adicionales tienen que compensar |j|. Hoeffding da ≤2exp(−j²/(2h)), y sumar sobre j acota la longitud esperada. Por Jensen, E[Sₕ^(−r)]≥(E[Sₕ])^(−r). El resultado se refiere a Sₕ en el plazo determinista; la magnitud de los momentos inversos del intervalo completo al descenso sigue abierta.

[Traslado y certificación de las seis palabras](cotejar_hueco_de_dos.py) · [Lemas Lean del prefijo y de la altura](CigarrasOrdenCola.lean) · [Evidencia](evidencia_hueco_de_dos.txt).
