# Ratón y Leonas · Una salida larga sin paso por niveles nuevos

15 de diciembre de 2026 · [Rachas](RACHAS_SIN_TOPE.md) · [Muchas salidas](SALIDAS_LARGAS.md) · [Lean](CuartoSalida.lean) · [Control](evidencia_salidas_largas.txt)

**En cada uno de los 6800 padres hay una progresión para cada s≥200 en la que más del 56,64 % de los orígenes carece de certificado de tres sitios hasta 16+s+⌊s/4⌋.** La densidad es relativa a esa progresión. Se permiten todos los visitantes menores y todos sus tiempos.

Usar T(n)=n/2 en pares y (3n+1)/2 en impares positivos, continuando tras el 1. Con n=a+Mt, M=9·2¹⁶, X=T¹⁶(n)=x+3ᵖt y d=⌊s/4⌋, pedir

    X+1=2ˢq,    3^(s+1)q ≡ 1 (mod 2ᵈ).

Es una clase de t módulo 2^(s+d). Desde 16 se leen exactamente s impares, luego un par, un impar y d−2 pares. En efecto Y=3ˢq−1 es 2 módulo 4 y tras PI queda (3^(s+1)q−1)/4. El sitio final A y su izquierdo son

    A=(3^(s+1)q−1)/2ᵈ,    (A−c)/3=(3ˢq−B)/2ᵈ,
    c=A mod 3∈{1,2},    B=(1+c·2ᵈ)/3.

Por [tres sitios](TRES_SITIOS.md) basta acotar las visitas al centro y al izquierdo. Para ambos escribir el objetivo como (3^(s+b)q−D)/2ᵈ, con (b,D)=(1,1) o (0,B).

## Qué ocurre al invertir

Usar el [argumento de pendientes y términos formales](SALIDAS_LARGAS.md#3-qué-visitas-puede-haber-en-un-sitio-admisible) con d pasos. Con v≤d impares invertidos la pendiente supera uno, ya que 2^(−d)(3/2)^(s−d)>1. Después de invertir d pasos, w de ellos impares, el valor es 3^(s+b−w)q−z. La magnitud z es entera positiva y no supera 2^(d−w). En efecto se empezó con D/2ᵈ∈(0,1], un par inverso duplica y un impar inverso transforma z en (2z+1)/3.

Si z=1, recorrer formalmente hacia delante la palabra desde −1, con numerador de signo cambiado m y denominador 2ⁱ. Se empieza en m=1. P conserva m e I lo lleva a 3m−2ⁱ. Por inducción m=2ⁱ, 2m=2ⁱ o 4m≤2ⁱ. Este hueco excluye 3m=1+c·2ᵈ en d≥2. Para terminar en m=1, la última I sólo puede partir de i=1, por el mismo hueco y la comprobación de i=0,1. Así w≤1 y sólo es posible el centro. El visitante pasó por 3ˢq−1 o 3^(s+1)q−1. [A21](RACHAS_SIN_TOPE.md) acota su unión por menos de 0,4325 incluso bajo la condición binaria de salida.

Para z≥2, mientras v≤s+b se conserva la integridad y cada inversión impar multiplica la magnitud a lo sumo por 3/4. Con r pares en total se tiene

    2≤zᵥ≤2ʳ(3/4)^(v−d).

Si v<s+b al terminar, la pendiente supera uno al sustituir la cota de 2ʳ en (3ᵖ/M)2^(r+b−d)(3/2)^(s+b−v). Si se llega a v=s+b, entonces J=r+b−d cumple 2ᴶ≥2(32/27)ᵈ≥128. Se llega a 2ᴶ(X+1)−zᵥ con a lo sumo 2ᴶβ magnitudes posibles, β=(27/32)ᵈ. Cobrar una sola vez cada sitio da 12000·4^(−J) por magnitud. Como 2ᴶβ≥2, la suma de 2^(−J) sobre esos J es a lo sumo β. Los dos objetivos juntos cuestan a lo sumo 24000β²<0,0011. Resta más de 1−0,4325−0,0011=0,5664.

Esta prueba escrita comparte el potencial y la justificación de densidad de [las salidas largas](SALIDAS_LARGAS.md). Lean comprueba el hueco, la exclusión del izquierdo, el peso del centro, la contracción y las constantes. El [control físico](control_salidas_largas.py) recorre los primeros representantes de cada padre para s=200,201,202,203. No se infiere una obstrucción perpetua.
