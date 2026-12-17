# Ratón, Leonas, Cigarras y Vicuñas · Marcas por encima de la ventana normal

17 de diciembre de 2026 · C188, B179 y A178 · [Ventana](VENTANA_MARCAS.md) · [Ascensos](EXCURSION_MARCAS.md) · [Evidencia](evidencia_altura_marcas.txt)

Sea T(x)=x/2 para x par y (3x+1)/2 para x impar, prolongado tras 1. Tomar X entero positivo, h=⌊log₂ X⌋ y M=⌊X^(1+λ)⌋. Contar en Vₕ las primeras marcas z=27n+20 con 8z>9M+7 detectadas en fechas de 2 a h desde algún x≤X, una vez por índice. Escribir H₂ para la entropía binaria, p=log₃ 2, η=(3/4)log₂ 3−1 y γ=log₂(3/2).

**Para η<λ<γ fija y u=p(1+λ) se tiene**

    Vₕ = Θ_λ(X^H₂(u) / √log X).

Para λ≥γ se tiene Vₕ=0. El orden de magnitud en el intervalo abierto complementa el equivalente hasta λ=η de la [ventana normal](VENTANA_MARCAS.md). En particular, la raíz de logaritmo en el denominador corresponde al régimen estrictamente superior. Cada marca identifica un [mínimo distinto](DETECTOR_TECHO.md) bajo M. La cota superior sólo cuenta componentes visibles en el plazo.

## Cota superior por palabras

Una visita exterior en fecha j≤h exige gⱼ=3^r/2ʲ>K/2 para K=M/X y peso r. Esto fuerza j≥c_λ h para h suficientemente grande pues gⱼ≤(3/2)^j. Contar orígenes en dos períodos de longitud 2ʰ y cambiar la ley de bits justos a bits independientes de probabilidad u de uno. Poner

    α=log₃(u/(1−u)),     C=(1+3^α)/(2·2^α).

Aquí α>1, C>1 porque C vale uno en α=1 y la derivada de ln C es entonces positiva y creciente. El cociente de la masa justa por la nueva es C^j/gⱼ^α. La masa por peso bajo la nueva ley es O_λ(1/√j) por Stirling. Sumar gⱼ^(−α) sobre pesos con gⱼ>K/2 cuesta O_λ(K^(−α)) por la razón geométrica. Sumando en j se obtiene

    Vₕ ≤ O_λ(X C^h K^(−α)/√h).

El término en j=h domina la serie. La identidad 1+log₂ C−αλ=H₂(u) da la cota anunciada.

## Error uniforme en un ascenso

Si los primeros j pasos directos tienen rⱼ impares y se cumple 3rⱼ≥2j para cada j≤i, entonces

    3^rᵢ x ≤ 2ⁱ Tⁱ(x) < 3^rᵢ(x+9).

En efecto, la corrección dividida por 3^rᵢ es la suma de 2ʲ/3^(1+rⱼ) en las fechas j<i de entrada impar. Como 2ʲ/3^rⱼ≤(26/27)^j por 54³<26³·9, resulta menor que nueve. Dos orígenes con el mismo i, peso, valor final y residuo módulo 16 coinciden. [AlturaMarcas](AlturaMarcas.lean) certifica la corrección, la inyectividad y la desigualdad de crecimiento usada en el borde.

## Familia inyectiva

Tomar x en [2^(h−1),2ʰ), de modo que sus primeras h−1 paridades recorren todas las palabras una vez. Sean

    i=h−3,    r=⌈log₃(8·2ⁱ M/X)⌉ = uh+O(1).

Usar un primer bloque de longitud i−12 y peso r−12, seguido de doce unos y de 01. En el primer bloque fijar 36 unos en cada extremo. El centro de longitud d=i−84 y peso l=r−84 tiene l/d→u>3/4. Para h grande al menos la mitad de los centros sirven para que todos los prefijos y sufijos del primer bloque tengan al menos dos tercios de unos.

En efecto, para un centro uniforme de peso fijo, el número Z de ceros en los primeros j puestos cumple E 2^Z≤(5/4)^j por extracción sin reemplazo. Se expande el producto de uno más el indicador de cero en cada puesto. Si falla la condición a longitud 36+j, entonces Z>(36+j)/3. La probabilidad de fallo allí es a lo sumo 2^(−12)(200/201)^j pues (5/4)/2^(1/3)<200/201. Al sumar en ambas direcciones se pierde como máximo 402/4096. Los unos finales sólo ayudan.

Por la cota anterior el valor y=Tⁱ(x) cumple 2M<y<48M para X grande, usando x>X/4 y x+9<2X. Durante los doce pasos impares y+1=(3/2)^12(T^(i−12)(x)+1), así que T^(i−12)(x)<M. Por los sufijos del primer bloque las fechas anteriores tampoco superan M, pues 3^(2/3)>2. Las doce entradas impares siguientes no son eventos.

Los dos bits 01 y los impares previos fuerzan y≡2 módulo 4 e y≡−1 módulo 9. Se tiene y=36n+26, con (2y−1)/3=24n+17>M. Así ocurre el primer evento de la [construcción por ascensos](EXCURSION_MARCAS.md) y se ve z=27n+20 en la fecha i+2=h−1. Las cuatro primeras entradas impares fuerzan x≡15 módulo 16. A igualdad de marca se repite y y, por inyectividad, el origen. Resultan al menos binom(d,l)/2 marcas. Por Stirling y l=ud+O(1) se obtiene el orden inferior.

## Extremo superior

Para todo j se cumple Tʲ(x)+1≤(3/2)^j(x+1) por inducción. Si h<2 no hay visita. En caso contrario el evento que daría la visita tendría fecha j≤h−2, con

    Tʲ(x)+1 ≤ (4/9) X^γ(X+1) ≤ X^(1+λ).

El valor del evento tendría que superar M, lo que es imposible. Esto incluye λ=γ.

## Controles

    python3 -B control_altura_marcas.py --cortas 0 1 5 12 16 --anchos 1024 4096 --porcentajes 25 40 55 --centros 16

El [control](control_altura_marcas.py) verifica todos los prefijos densos de orígenes de 1 a 2ʰ para los anchos cortos. En los largos usa K=2^⌊ph/100⌋ para los porcentajes p solicitados y comprueba en órbitas directas las paridades, la primera marca y la separación de los índices. La cota de conteo y los órdenes asintóticos son pruebas escritas.
