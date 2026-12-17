# Ratón, Leonas, Cigarras y Vicuñas · Regreso por debajo de la marca

17 de diciembre de 2026 · C149, B140 y A139 · [Ascenso](CAIDA_DOBLE.md) · [Evidencia](evidencia_marca_acotada.txt)

Se añade una condición a la palabra de regreso. En cada prefijo, a lo sumo la mitad de sus entradas son impares. T actúa en los positivos, con T(x)=x/2 en pares y T(x)=(3x+1)/2 en impares, prolongado tras 1. En la realización de palabras también se admite T(0)=0.

## Cuánto se conserva

Sea D(k,l) la cantidad de palabras binarias de longitud k y peso l con la condición de prefijos. Con C(k,l)=binom(k,l) y C(k,−1)=0,

    D(k,l) = máx(0,C(k,l)−C(k,l−1)).

Fijar el último bit da D(k,l)=D(k−1,l)+D(k−1,l−1) cuando k,l>0 y 2l≤k. Fuera de esa región el peso cero da una palabra y 2l>k da cero. Pascal y la igualdad de los dos binomiales centrales para 2l=k+1 prueban la fórmula por inducción. Si 7l≤3(k+1), la razón de los términos restados da 4D(k,l)≥C(k,l). [BalotaRegreso](BalotaRegreso.lean) verifica la fórmula en la región 2l≤k+1 y la cota de un cuarto.

[PrefijoRegreso](PrefijoRegreso.lean) realiza al menos D(k,l) opciones en cada progresión a+bi con a,b naturales, b impar y 0≤i<2^k. En una trayectoria que cumple la condición, si 0<j≤k y r es el peso del prefijo de longitud j, se tiene 4·3^r≤3·2^j. Para z≥3·2^k,

    2^j Tʲ(z) < 3^r(z+2^j) ≤ 2^j z.

Por tanto todos los iterados desde el primero hasta el k-ésimo quedan estrictamente por debajo de z. No se exige que cada paso sea descendente.

## El extremo de la octava

En la [construcción anterior](CAIDA_DOBLE.md) escribir h=⌊log₂ X⌋, i=n+16, r=w+16 y k=h−3−i. El origen auxiliar x está en [2^(h−1),2^h), cumple x≡15 módulo 16 y Tⁱ(x) es par. El caso x=2^h−1 queda excluido porque Tⁱ(x)+1=3^i·2^(h−i) sería par. Por la congruencia, x+9≤2^h≤X. Así la [corrección del ascenso](ALTURA_MARCAS.md) y 3^r X≤24·2ⁱ M dan

    2M < y=Tⁱ(x)=36a+26 < 24M,     M < cₐ=24a+17 < 16M.

Después de dos pasos se visita z=27a+20>M≥3·2^k. El regreso no supera z y alcanza [1,Y] en k pasos bajo la misma desigualdad de altura que antes. [BloqueRegreso](BloqueRegreso.lean) une las palabras y afina el extremo. [MarcaAcotada.indices](MarcaAcotada.lean) conserva una primera marca distinta por origen y las cotas del regreso. El [paso a los mínimos](TODO_BANDA.md) debe tener en cuenta que el mínimo de la componente de x puede ser otro entero.

## Control

    python3 -B control_marca_acotada.py --hasta 16 --trayectorias 1024 2048 4096 --centros 64

El [control](control_marca_acotada.py) enumera tres progresiones para cada longitud de 0 a 16. En k=16 se cuentan 12870 palabras válidas por progresión sumando todos los pesos. En los ensayos de trayectorias se usa un techo diádico y el nivel de regreso ajustado al peso. Para h=1024, 2048 y 4096 hay respectivamente 19, 5 y 19 orígenes distintos. En h=2048 varios desplazamientos dan la misma palabra central y se usa la misma cola para todos. Se verifica que coincidir en el índice implica coincidir en el origen.
