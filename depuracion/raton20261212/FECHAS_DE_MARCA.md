# Dos fechas posibles por defecto

[Clases de marca](CLASES_DE_MARCA.md) · [Lean](FechasMarca.lean) · [Control independiente](control_fechas_marca.py) · [Evidencia](evidencia_fechas_marca.txt)

Partimos de U(b)=(9^b−1)/8, b≥2. Cada paso aplica T(x)=x/2 en pares y (3x+1)/2 en impares. Si se alcanza 1 por primera vez en τ pasos con s entradas impares, ponga q=2b+s y D=2q−τ. La clase de b consta de todos los índices que llegan con ese D. El caso b=1 es una clase aparte con τ=0 y D=4.

Para D≥5 defina r como el menor entero no negativo con

    8·4^r > 2^D·3^r,       t₀ = 2r−D.

Existe pues (4/3)^r crece sin cota. Además r>D/2 porque log₂(4/3)<1/2 y D≥5. La fecha se calcula comparando enteros, por ejemplo mediante búsqueda binaria entre 0 y 3D dado que (4/3)^3>2.

**Una clase no vacía de defecto D sólo admite primeras llegadas en t₀ y t₀+2. Para D≤14 260 579 892 la única fecha es t₀.** Dos primeras llegadas del dominio distan a lo sumo dos pasos si y sólo si sus índices comparten clase. Una diferencia de un paso es imposible. Los resultados no suponen la llegada de todos los índices ni aseguran que exista una clase para cada D.

## Qué se usa de Pandas

Sea ρ el producto de 1+1/(3x) sobre las entradas impares anteriores a la primera llegada. Estas entradas son distintas y mayores que 1. Al multiplicar las razones de los pasos se tiene ρ=2^τ/(3^s U(b)). Usamos dos desigualdades del [certificado de entradas de Pandas](../revision20261209/PANDAS_ENTRADAS.md).

* En cualquier primera llegada, ρ<3/2.
* Con a lo sumo 2^35 impares, ρ<4/3.

El certificado combina prueba escrita y controles enteros anteriores. [FechasMarca.lean](FechasMarca.lean) toma explícitamente estas desigualdades como hipótesis, en forma de productos cruzados. No se ha formalizado aquí la verificación del certificado de Pandas.

## La escala del reloj

Siempre hay algún impar antes del 1. En efecto U(b) termina en 0 o en 1 en base diez por la recurrencia U(b+1)=9U(b)+1. Ninguna potencia positiva de dos termina en esos dígitos y U(b)>1. El primer impar x satisface x≤U(b), de modo que ρ≥1+1/(3U(b))>1+1/(8U(b)). Queda

    1 < R = 8·2^τ / 3^q = (1−9^(−b))ρ = 8·4^q / (2^D·3^q) < 3/2.

A D fijo, cada unidad adicional de q multiplica R por 4/3. Así q≥r y q≤r+1, pues (4/3)²>3/2. Si ρ<4/3 necesariamente q=r. Incluso sin ese último presupuesto basta que 8·4^r/(2^D·3^r)≥9/8 para descartar r+1.

Sean dos primeras fechas τ y τ+h, h≥0, y pesos ajustados q y q'. El cociente de los R es 2^h/3^(q'−q), estrictamente entre 2/3 y 3/2. Para h=0 se fuerza q'=q, para h=1 no hay entero admisible y para h=2 se fuerza q'=q+1. En los dos casos posibles los defectos son iguales. La recíproca se acaba de probar con las dos fechas. Es el contenido de **mismo_defecto**.

## Un corte obtenido con enteros

Ponga L=2^35. Lean verifica por cálculo de enteros que 3^190537<2^301994. De aquí (4/3)^190537>2^79080. Si

    D ≤ 3+⌊79080(L+3)/190537⌋ = 14 260 579 892,

entonces (4/3)^(L+3)>2^(D−3), r≤L+3 y q≤L+4. Se sigue s=q−2b≤L. Entra la segunda desigualdad de Pandas y se concluye q=r. El corte es suficiente, sin pretensión de optimalidad. Una llegada en t₀+2 exigiría ρ>4/3 y, por tanto, el [reloj extremo de Pandas](../revision20261209/PANDAS_RELOJ_EXTREMO.md) en algún sufijo.

## Decidir con una sola marca

En t₀ se comprueba si la marca (sitio, peso ajustado) vale (1,r) o, sólo para D por encima del corte, (4,r+1). En el segundo caso se llega por 4→2→1. Para la necesidad, si la primera llegada fuese t₀+2, la única preimagen positiva de 1 distinta de la vuelta en dos pasos es 4. En el sentido inverso, cualquiera de las dos marcas certifica una visita con defecto D y el defecto no cambia en vueltas posteriores. Este test vale incluso para un candidato del que no se conoce ninguna llegada. [prueba_unica](FechasMarca.lean).

El control calcula las primeras visitas paso a paso para 1≤b≤256 con límite 10000. Los 256 llegan, repartidos en 40 defectos. También coteja la fecha obtenida por potencias con los pares guardados en las seis clases de muestra del [conteo grande](evidencia_clases_grandes.txt). No recompone las filas ausentes de esa salida ni vuelve a recorrer todo el rectángulo. Se reproduce con

    python3 -B control_fechas_marca.py --hasta 256 --plazo 10000 --muestras evidencia_clases_grandes.txt
