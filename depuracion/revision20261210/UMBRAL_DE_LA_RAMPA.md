# Vicuñas. La garantía a dos relojes comparables empieza en el primer representante

En las [dos referencias](RELOJ_DEL_PRIMER_TRIT_LIBRE.md) se fijan H≥2, D≥8, M≥2 y los positivos x≡−1 mod 2^(H+3), qx≡r mod 3ᴹ. Si **H≥D−1**, la precisión que conserva simultáneamente el cuarteto hasta 2x y el mínimo 64x+35 de A=3 mod 24 para x suficientemente grande los conserva para **todo x positivo de la clase**. Lo mismo vale para la exclusión sola de visitantes menores. Los dos relojes comienzan en cero y se usa T(n)=n/2 en pares, (3n+1)/2 en impares. La conclusión trata la garantía sobre una clase completa. Cuando falla esa garantía, el primer miembro individual puede aún conservarla.

Por ejemplo, para H=D=8 y M=4, el primer x de ambas referencias es 143359. Los únicos orígenes hasta 2x que alcanzan algún sitio de su ventana en ocho pasos o menos son 143359, 191145, 215039 y 286718. El destino alcanza el 1 en 76 pasos del atajo. Con H=D=24 el primer representante a la precisión mínima conjunta M=12 vale 47575621173247.

## Comparación de tamaño para cada palabra

Sea a el resultado de invertir una palabra de h≤D pasos con s salidas impares desde y=(3/2)ʲ(x+1)−1, j≤H. Su pendiente en x es R=2^(h−j)3^(j−s). Vale a=R(x+1)−c con 0<c≤2^(h−s). En efecto, en el sitio inicial c=1. Una inversión par duplica c y una impar la cambia por (2c+1)/3. Todo techo ≥1 se conserva en la impar y se duplica en la par. La afirmación afín vale incluso para palabras que no dan un origen entero.

Para K en {1,2,64} y x+1≥max(32,4·2ᴰ), probamos que R>K implica a≥Kx+K y R<K implica a<Kx. El primer caso se sigue de (R−K)(x+1)≥2^(h−s). Para el segundo basta (K−R)(x+1)≥K. Si R=K la comparación se decide por el aditivo fijo.

Pongamos u=s−j y K=2ᵏ. Para u≥1 la razón R/K es una potencia de dos dividida por 3ᵘ. Todos los cocientes z de esa forma satisfacen

    z>1 implica 2ᵘ(z−1)≥2/3,       z<1 implica 2ᵘ(1−z)≥4/9.

Para 1≤u≤127 se comprueban en enteros las potencias de dos adyacentes a 3ᵘ, donde se producen los mínimos. Para u≥128 se aplica la [separación de ganancias](ANTEPASADAS_ORDENADAS.md) deducida de la [ecuación (7) de Rhin](../cst20260930/revision_rozier_20261016/REVISION.md). La razón mayor sobre menor entre las dos potencias supera o iguala 1+(2u+2)⁻¹⁴. En el sentido inferior se pierde a lo sumo un factor dos al invertir esta cota. Se tiene 2ᵘ≥2(2u+2)¹⁴ en u=128 y para todo u posterior por el cociente de términos consecutivos. Como u≤s≤h y x+1≥4·2ʰ, las dos separaciones implican las comparaciones requeridas. Para u=0 las razones distintas de uno están fuera de (1/2,2).

Para u<0 escribimos R=2ᵉ(3/2)ᵛ con e=h−s≥0, v=−u≥1. Para e≥7 o v≥12 la pendiente es al menos 128. En la caja restante se verifica en enteros R−K≥1/4 por arriba y 32(K−R)≥K por abajo. Esto termina la comparación. La hipótesis H≥D−1 hace automático el tamaño exigido, pues x+1 es un múltiplo positivo de 2^(H+3).

Una palabra legal para un x sigue siendo legal en toda una subprogresión infinita de su clase. Cada inversión impar consume una cifra ternaria y la rampa conserva los bits del destino. La pertenencia a A también se conserva al refinar la subprogresión. Una recta de origen de pendiente ≤2 que asintóticamente siempre pertenece al cuarteto debe coincidir idénticamente con una de sus cuatro rectas, pues con cada una tendría a lo sumo un cruce aislado en otro caso. Las pendientes mayores se excluyen ya en cada x positivo por la comparación. Para A se usa K=64 y 35<64. La palabra que construye 64x+35 ya es legal en cada representante. El mismo argumento con K=1 transporta la ausencia de menores.

El [verificador](cotejar_umbral_de_la_rampa.py) calcula las separaciones, comprueba las expresiones racionales por iteración en palabras cortas y reconstruye árboles físicos completos para las dos referencias en cuatro ventanas. [Salida](evidencia_umbral_de_la_rampa.txt). [Lean](VicunasUmbralRampa.lean) prueba la cota de la pérdida y los lemas finales de comparación. La separación trascendente se apoya en la prueba publicada de Rhin.
