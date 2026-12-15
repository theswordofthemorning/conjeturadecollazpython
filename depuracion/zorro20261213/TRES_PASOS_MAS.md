# Ratón y Leonas · Cuando el menor necesita tres pasos más

15 de diciembre de 2026 · [El indicio](RELOJ_MINIMO.md) · [Los demás índices](PREFIJO_PIP.md) · [Control](evidencia_familia_tardia.txt)

**Para cada H≥23 hay una progresión infinita cuya primera visita afín obliga al menor a dar exactamente H+3 pasos.** El menor es único en esa fecha y viene dado por 9m=8n+7. Se puede exigir además cualquier espera finita para que el origen baje de su valor inicial, eligiendo una subprogresión.

## Convención y límite

En enteros positivos, T divide por dos los pares y lleva un impar x a (3x+1)/2. Los relojes empiezan en cero y continúan tras el 1. Escribimos X=Tᴴ(n), w para el número de entradas impares desde el tiempo 0 hasta H−1, p=w+2. La visita directa F exige un menor m>0 que llegue a X en j pasos de peso v, con

    v≤p,    B=2ʲ·3^(p−v)≤9·2ᴴ.

Es [equivalente](MESETA_UNIVERSAL.md#qué-visita-se-admite) a poder usar un visitante afín en toda la progresión n+9·2ᴴu con reloj fijo. La pendiente del visitante es B. Por tanto j≤H+3. En el extremo, necesariamente v=p y B=2ʲ. Se estudiará la primera fecha con esta propiedad. Se dejan libres los encuentros aislados que no cumplan el requisito afín.

## Una sola pareja de orígenes

Tomar t≥0 y definir

    N=9426031+18874368t,     M=8378695+16777216t,
    L=7165977+14348907t,     9M=8N+7.
    X=T²¹(N)=3L−1,          T²⁴(M)=3X+2.

Los pesos iniciales son 14 y 17. Descomponer L=2ˢz, z impar, y poner U=3ˢz. Al avanzar s entradas impares se obtiene Y=3U−1 en N y 3Y+2 en M. Si U≡1 módulo 4, escribir Y=4q+2. Al avanzar dos pasos más, las entradas del primero son par e impar, las del segundo par y par. Los dos llegan a 3q+2. El origen tiene H=23+s y el menor j=26+s.

Para cada s basta resolver L≡2ˢ·3ˢ módulo 2^(s+2). La pendiente de L es impar y 3²≡1 módulo 4. Esto elige una clase completa de t y, con ella, una progresión de N de paso 9·2ᴴ.

## Por qué es la primera reunión y por qué el menor es único

Sea h=21+s. Con presupuesto 9·2ʰ se examinan también visitantes sin imponer el orden. En Y con exponente 16+s sólo llega el propio N en h pasos. En 3Y+2 con exponente 17+s sólo llega M en h+3. Para demostrarlo basta que 2ˢ divida X+1, incluso cuando haya más impares.

1. La [cota de retroceso](MESETA_UNIVERSAL.md) con siete pares y K=18 permite quitar s−min(s,18) pasos impares de los dos relojes, conservando el visitante. Se usa 2¹⁹·3⁷=1146617856<1162261467=3¹⁹.
2. Para cada a de 0 a 18 el índice 186229 módulo 2ᵃ da la única clase con esos a impares. En efecto, 21497931+43046721·186229=2¹⁸·30580785. La [tabla de inversas](UnicaTardia.lean) sólo admite la identidad en el centro y el visitante de coste máximo en el lado derecho. La [lectura de la tabla](RelojTardio.lean) traslada ambos resultados a todo índice y a toda longitud.
3. Al primer par se llega a Y/2≡1 módulo 3. Sólo tiene predecesor par. Un visitante de reloj cero incumpliría 9·2^(h+1)<3^(16+s). Por ello no hay menor en h+1. Cualquier F anterior se habría prolongado hasta allí.
4. Al retroceder desde 3q+2, el reloj cero sigue excluido. La entrada impar volvería a Y/2. La par lleva a 6q+4, que vale 1 módulo 3. Al retroceder otro par se llega a 3Y+2. La unicidad del lado derecho da M y su reloj.

[TresPasosMas](TresPasosMas.lean) certifica la primera visita y la unicidad. [FamiliaTardia](FamiliaTardia.lean) certifica las progresiones y la ausencia de descenso hasta H. Para cada K≥0 se puede escoger una subprogresión que permanece arriba hasta H+K. El entero puede cambiar con K. Esto no produce una órbita infinita sin descenso.

Lean 4.32.2 verificó estos cuatro módulos con `#print axioms` y a lo sumo propext, Classical.choice y Quot.sound. Usar el orden de los enlaces, con las dependencias de [AntesDeBajar](AntesDeBajar.lean) y [ParesEnPie](ParesEnPie.lean). El [control por trayectorias](control_familia_tardia.py) verifica dos representantes de cada salida para 0≤s≤128 y los casos tempranos del [prefijo completo](PREFIJO_PIP.md).

    python3 -B control_familia_tardia.py --limite 128
