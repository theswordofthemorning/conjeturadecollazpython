# Ratón, Leonas, Cigarras y Vicuñas · Las flechas de coste uno

17 de diciembre de 2026 · C111, B102 y A101 · [Lista](LISTA_TERMINALES.md) · [Separación](PARES_SEPARADOS.md) · [Evidencia](evidencia_flechas_unitarias.txt)

## Entradas y salidas

Trabajamos con T en positivos, a/2 para pares y (3a+1)/2 para impares, incluso después de 1. En la lista libre, cada terminal s>1 tiene un único n≥0 con F(s)=36n+27. Aquí F(s)=3ʳv para s+1=2ʳv con v impar. La flecha pasa por t=18n+13 y cuesta 1+A(t) en el reloj de entradas pares. **Cuesta uno exactamente cuando t ya es terminal.** En efecto, t≡1 módulo 3 impide la primera reducción gratuita R. Cualquier otra bajada sumaría al menos una unidad. Se excluyen las esperas en 1.

Denotemos esa flecha por s→t. Se tiene s≤16n+11, ya que s es hoja de ese valor. Por tanto

    9s+5 ≤ 8t,      T^(r+1)(s)=t.

Las primeras r entradas son impares y la siguiente es par. La llegada a 1 es equivalente en ambos extremos. La imagen consiste en los terminales t≡13 módulo 18. Cada uno determina n y su único antecesor, la hoja de 16n+11. Cada terminal tiene a lo sumo un sucesor de coste uno. Retroceder siempre termina por decrecimiento. Así, **Collatz equivale a la llegada a 1 de los terminales mayores que 1 fuera de 13 módulo 18**, por inducción y por la reducción de cualquier positivo a una hoja con fin común. [FlechaUnitaria](FlechaUnitaria.lean) formaliza estas afirmaciones.

En particular, cuando 54p+13 es terminal, tiene un antecesor estrictamente menor con n=3p. Es el caso de las familias de [fecha propia positiva](FECHA_ELEGIDA.md) que tienen esa hoja inicial. La comparación aquí es por valor del terminal. La comparación por código elegido requiere el [criterio de la fuente entrante](FUENTE_ENTRANTE.md).

## ¿Puede seguir la cadena?

Fijado s terminal mayor que 1, son equivalentes las siguientes condiciones.

1. Desde s hay cadenas de coste uno de todas las longitudes.
2. Para toda fecha i≥0 con Tⁱ(s) par se cumple T^(i+1)(s)≡3 módulo 4.

Por unicidad del sucesor, los tramos del primer punto son compatibles. Cada flecha empieza por al menos dos entradas impares y termina tras consumir una entrada par, de donde se obtiene el segundo punto. Recíprocamente, la condición da t≡3 módulo 4. Además t≡1 módulo 3. Al aplicar la misma condición en la próxima entrada par se obtiene F(t)≡7 módulo 8, así que t es terminal. Se puede repetir. [CadenaUnitaria](CadenaUnitaria.lean) certifica ambos sentidos.

La segunda condición equivale a tener al menos dos impares entre entradas pares consecutivas en la sucesión de fechas pares. Si un positivo cualquiera la satisface, tras una racha impar y el par que la sigue alcanza un terminal con esa propiedad. Si empieza en par, primero se consume ese par. En cada triple consecutivo hay al menos dos impares, por lo cual 8·T³(x)≥9x en toda la cola. [DivergenciaUnitaria](DivergenciaUnitaria.lean) prueba en particular que Tʲ(x)>M para j≥3M. **Una cadena infinita daría divergencia. Su existencia queda abierta.** La ausencia de tales cadenas tampoco resolvería por sí sola los demás patrones de paridad.

## Toda longitud finita ocurre exactamente

Dados k,m≥0 poner w=6m+1. Los k+1 nodos son

    sᵢ = 48·8^(k−i)·9^i·w−5,      0≤i≤k.

En efecto, 48z−5 es terminal para z≥1, con r=2 y n=3z−1. La salida pasa por 54z−5 y se alcanza la igualdad 8t=9s+5. Si 8 divide z se obtiene el nodo siguiente. Al final z es impar y 54z−5≡1 módulo 4, mayor que 1. Al principio 3∤z y el primer nodo carece de antecesor de coste uno. [LongitudUnitaria](LongitudUnitaria.lean) prueba que hay inicios arbitrariamente grandes para cada longitud exacta, incluido k=0.

## Control independiente

    python3 -B control_flechas_unitarias.py --hasta 65536 --largo 128 --muestras 8

El [programa](control_flechas_unitarias.py) compara las hojas por bajadas, el reloj con prioridad R y los pasos directos de T. Entre 2 y 65536 hay 5461 terminales, 910 con entrada, 1368 con salida y 226 con ambas. Las 1032 cadenas de la familia aportan 66048 flechas y se verifican ambos extremos. Son conteos finitos. La [ley de longitudes](LEY_UNITARIA.md) estudia la densidad natural.
