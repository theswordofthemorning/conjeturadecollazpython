# Ratón, Leonas, Cigarras y Vicuñas · Cuando ninguna consulta menor alcanza el prefijo

16 de diciembre de 2026 · [Triángulo](TRIANGULO.md) · [Visitante mínimo](ENTRADA_EXTERNA.md) · [Lean](EntradaMenor.lean) · [Control](control_entrada_menor.py)

**Si 3^(m+1) divide k y x=9k+2 empieza con i entradas impares, ningún extremo de ninguna consulta de índice l<k alcanza Tⁱ(x) en hasta i+m pasos propios.** Se puede imponer esta obstrucción en al menos 2^(0,914h) orígenes de cada franja suficientemente alta, con un plazo propio de ⌊h/100⌋ y permitiendo al origen todos los pasos hasta h.

## Enunciado local

Sobre positivos usar T(n)=n/2 en pares y (3n+1)/2 en impares, sin parar en 1. R(n)=9n+2. Una consulta Bien(l) pide que las trayectorias de 9l+2 y 81l+20 se encuentren, con tiempos independientes. Sean k,m,i,j naturales desde cero, x=9k+2, 3^(m+1) divisor de k y 2ⁱ divisor de x+1. Si Tʲ(A)=Tⁱ(x) con j≤i+m, entonces

    A≥6k+1   y   A no pertenece a {9l+2, 81l+20} para ningún 0≤l<k.

Para i=0 y m≥1 el mínimo se alcanza porque T(6k+1)=x. En particular 12(A+1)>x para toda entrada admitida. El [teorema barrera](EntradaMenor.lean) incluye i=0, k=0 y la igualdad j=i+m. La divisibilidad importa. En k=2 el sitio x=20 ya es el extremo derecho del índice 0. Para k=66 el extremo derecho del índice 52 llega en seis pasos.

## Forma de una entrada a la racha

Si Tʳ(A)+1=3ʳv, existen q,M tales que A+M=q·2ʳv y se da uno de los casos

    (q,M)=(1,1),     (q,M)=(3,2),     q≥9 y 1≤M≤q/2.

En r=0 sirve el primero. Para r>0 aplicar la hipótesis a T(A) con v sustituido por 3v. Si A es par las nuevas coordenadas son 3q y 2M. Si es impar son q y (2M+1)/3. La integridad excluye esta última operación en (3,2). Los tres rangos se conservan.

Escribir x+1=2ⁱv, de modo que Tⁱ(x)+1=3ⁱv. Si j<i, aplicar la forma con r=j y con 3^(i−j)v en lugar de v. El factor B=2ʲ3^(i−j)v satisface B≥x+1 y 9 divide B porque 3 divide v. En el primer caso A=B−1 es 8 módulo 9, en el segundo A=3B−2 es 1 módulo 3 y en el tercero A≥9x. Siempre se obtiene el enunciado, pues el mayor extremo derecho anterior, si existe, vale 9x−79.

## Retirar las cifras comunes

Supóngase j=i+d, 0≤d≤m. Aplicar la forma a Tᵈ(A) en los últimos i pasos. Entonces

    Tᵈ(A)=u+9qk,    u=3q−M,    u∈{2,7} o u>20,    u+1≤3q.

Como 3^(d+1) divide k, el segundo sumando es múltiplo de 3^(d+3). Se puede retroceder d pasos retirando esa traslación. Si T(a)=b+3L y b>0, la preimagen correspondiente es 2b para a par y (2b−1)/3 para a impar. En el segundo caso es entera por la ecuación y positiva. La diferencia con a es 6L o 2L. La paridad se conserva y en cada paso se pierde a lo sumo una potencia de tres. Resulta un entero B>0 con Tᵈ(B)=u, B≡A módulo 27 y con las mismas paridades que A en esos d pasos.

La desigualdad Tᵈ(A)≥u+3(u+1)k se transmite hacia atrás como a≥b+3(b+1)k en cada par de posiciones correspondientes. En un paso inverso impar se conserva el factor de b+1 y en uno par se gana margen. En particular A≥B+3(B+1)k≥6k+1. Si A=9l+2 con l<k, B≥2 por su resto y la desigualdad da A≥x.

Si A=81l+20 con l<k, la misma desigualdad exige B<26. Su resto fija B=20. Para este extremo hace falta conservar un margen más preciso. Usar a≥b+c(b)k con c(b)=3(b+1), salvo en la tabla

| b | 4 | 5 | 8 | 10 | 20 |
|---|---:|---:|---:|---:|---:|
| c(b) | 18 | 24 | 36 | 48 | 96 |

Ningún u final está en la tabla. En una preimagen par basta c(b)≤2c(T(b)) y en una impar 3c(b)≤2c(T(b)). Las cinco excepciones cumplen igualdad por el camino 20→10→5→8→4→2. Para los demás b el margen básico se conserva. Así A≥20+96k, imposible para el índice menor. Esta es la razón de usar el residuo módulo 27, suficiente para distinguir 20 entre los valores permitidos.

## Dos progresiones y el mismo exponente

Fijar 2ʰ≤k<2^(h+1), D=⌊(log₂ h)/4⌋ y m=⌊h/100⌋. Se cuentan orígenes, con h pasos de T en cada reloj de la reunión directa y m pasos propios en la búsqueda de visitantes. Se obtienen dos conjuntos por separado.

1. En k≡0 módulo 3^(m+1), el menor visitante de algún Tⁱ(x), 0≤i≤h, es 6k+1. Ningún extremo de una consulta menor visita esos sitios en ese plazo propio.
2. En k≡66 módulo 81, Bien(k) se deduce de dos consultas menores por el [triángulo](TRIANGULO.md#qué-índice-disminuye).

En ambos conjuntos hay al menos 2^(0,914h) ejemplos para h grande donde x nunca baja de sí mismo hasta h y x no se reúne con ningún Rᵈ(x), 1≤d≤D, en los dos relojes hasta h. El primer conjunto elude también todas las reglas de la [tabla conjunta](TRIANGULO.md#cruce-sin-duplicados). En efecto k es múltiplo de 81 para h grande, ν₃(4x+1)=2 y x empieza impar, luego k es impar. Se excluyen las tres filas de módulo 27, la única clase triangular de w=2, las dos clases pares de la vuelta y la regla de las potencias.

**Cuenta.** Reutilizar la [construcción con los últimos bits determinados](ENTRADA_EXTERNA.md#2-orígenes-positivos-que-realizan-ese-resto). Para la primera progresión reservar n=⌊0,984h⌋ entradas libres antes de imponer el prefijo. El factor tres adicional cabe para h grande, ya que 3^(m+1)·2ⁿ≤2ʰ por log₂ 3<1,6 estrictamente. Para la segunda basta 81·2ⁿ≤2ʰ. En cada una, un bloque de 2ⁿ parámetros consecutivos induce todas las palabras de paridad de x de longitud n, por la pendiente impar. Fijar s=⌈0,011h⌉ impares iniciales. En las n−s entradas siguientes de x elegir impares independientes con probabilidad 643/1000. Todos los visitantes se leen de ese mismo origen. La ley se detiene en n.

La estimación de signo y altura del enlace citado depende sólo de ese bloque de palabras. Conserva masa positiva, deja Tⁱ(x)>x·(3/2)ᵐ para s≤i≤h con margen exponencial y excluye las reuniones a dos relojes al retirar una cola de peso bajo. El exponente de la cuenta es al menos 0,973 H₂(643/1000)>0,914. Para la primera progresión, las entradas de plazo j≤m durante la racha están cubiertas por el lema local. Después de la racha Tʲ(A)≤(3/2)ᵐ(A+1) para A≤9x+2 y el margen exponencial absorbe el factor constante. Esto excluye tanto los visitantes menores que 6k+1 como todos los extremos de índices menores. La entrada inmediata en x da el mínimo.

Si 1≤m=o(h), tomar n=h−2m−7, s=⌈h^(9/10)⌉+4m y añadir la condición 81 divisor de k en la primera progresión usando como módulo 3^max(4,m+1). Ambos bloques caben. La [misma prueba sublineal](ENTRADA_EXTERNA.md#4-relojes-sublineales-y-alcance) permite hacer tender p hacia log₃ 2 desde arriba. La [cota superior por peso](PREFIJO_IMPAR.md#1-por-qué-no-puede-haber-más) da para ambos conjuntos el exponente exacto H₂(log₃ 2)=0,9499555… También es el exponente de los pendientes de la tabla a plazo h, que están contenidos entre el primer conjunto y los pendientes de la reunión directa y el doble descenso.

## Control y punto abierto

[Resultados](evidencia_entrada_menor.txt) · [Axiomas y reproducción](TRIANGULO.md#reproducción). El control recorre el árbol inverso desde cada destino, con preimágenes 2z y (2z−1)/3 cuando esta última es entera. Para 0≤m≤10, 0≤i≤12 y 16 parámetros por par suma 1 213 984 visitas con multiplicidad hasta j=i+m. Verifica ambos restos y el mínimo en i=0 para m≥1. Lean certifica el lema local. Las estimaciones de población tienen prueba escrita y usan la misma separación logarítmica que el prefijo alto.

La barrera se refiere a entradas con plazo. No excluye una reunión futura ni caminos que usen consultas de otro tipo. Queda buscar cómo enlazar x en k múltiplo de potencias de tres sin exigir esa entrada corta. Los ejemplos no implican divergencia ni un ciclo ajeno al 1.
