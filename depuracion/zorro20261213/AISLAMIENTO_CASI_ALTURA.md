# Ratón, Leonas, Cigarras y Vicuñas · Cuántos quedan aislados al acercarse a la altura

17 de diciembre de 2026 · C273, B264 y A263 · [Visitantes](PESO_VISITANTES.md) · [Cola del código propio](COLA_CODIGO.md)

## C273 · Alcance del filtro de enlaces

Tomar T(a)=a/2 para el par positivo y (3a+1)/2 para el impar, incluso tras 1. Sean N=2^(h+1) y 2^h≤p<N. Se cuentan índices derechos elegidos p≡3,5,7 módulo 8. Desde ambos lados 9k+2 y 81k+20 de cada 0≤k<N se leen los terminales de P,D,R,V en las fechas de 0 a H. Se permiten todos los caminos por hojas compartidas.

Sean I los índices de la población cuyo derecho x=81p+20 queda aislado y B los que no tienen camino a un elegido de código menor que 2p+1. Para h grande, R=⌈h^(24/25)⌉, R+8≤H≤h−⌈h^(49/50)⌉ y β=H₂(log₃2) se tiene uniformemente

    2^(h−(1−β)H−O(R)) ≤ |I| ≤ |B| ≤ O(2^(h−(1−β)H)/(1+H)^(3/2)).

Así para H/h que tienda a c en [0,1] el exponente de ambas poblaciones en este rango es 1−(1−β)c. La cota superior es [C257](COLA_CODIGO.md), pues una hoja propia de código menor basta para tener enlace. La inferior no cubre H=h ni H=⌊6h/5⌋. No se elimina ningún padre de la inducción por este conteo. El interés para la copa es distinguir lo que puede hacer una regla con plazo corto de lo que requiere una fecha que dependa del origen.

## B264 · Las visitas que se adelantan mediante bajadas

Usar exactamente los índices y la ley de [C272](PESO_VISITANTES.md), con G=h−H, J₀=H+⌊G/2⌋. En X_H=T^H x se tiene 11 módulo 16 por el bloque 1101, luego λ(X_H)=2. Por el [prefijo exacto](PREFIJO_EXACTO.md), no se lee 1 pues X_(H+2) es mayor que 5. Cada otra hoja procede de una previa Y=Xᵢ, i≤H+2. Las dos previas de una misma fuente son y y 3y+2. Para comparar **el mismo valor** se pueden tomar dos pasos más y comparar 27n+20, común a ambas.

### Ajuste de los dos pasos finales


Conservar 1101 sin cifras nuevas. Las cotas de tamaño y de mᵢ siguen valiendo hasta H+4. La prueba de C272 conserva las diferencias positivas si se detiene al tocar **uno** en el bloque libre, pagando un factor 1/θ=5/3. Los dos unos iniciales no bajan la diferencia y en todo 1101 se pierde a lo sumo una unidad. En los casos de B263 con diferencia inicial ≤1 se toma la cota trivial. En la familia que llega a magnitud uno las primeras ocho diferencias después del bloque de inicio son ≥6, las demás ≥9. El riesgo conjunto de esa familia queda por debajo de 1/3. Dentro del bloque inicial después de R no se pierde ninguna unidad en esa familia. Para las demás comparaciones el factor constante conserva los o(1). La proyección en 20 no cambia. En consecuencia sobrevive una masa ≥1−1/2−1/3−o(1). Para el visitante, los dos pasos finales se incluyen en J, de modo que hay que tratar aparte las previas posteriores a J₀−2.

### Tamaño de cada hoja del mismo origen

En R, y=X_R tiene color F(x)≡3 y es la previa de s=54p+13. Todas las posiciones anteriores son impares. Para i>R, descartar ν₃(Xᵢ+1)≥m con m=⌊R/10⌋. En los primeros l≤m pasos desde X_R el numerador añadido Q en

    2^l(T^l z+1)=3^v(z+1)+Q

es positivo por el primer par y a lo sumo 3^(l−1) para l≥1. Se suma 2^k en la posición par k y se triplica en la impar. Como 3^(R+1) divide X_R+1, no hay que descartar nada allí. Después tomar la ventana final de m pasos. La valoración exigiría 3^v divisor de Q para v su peso. A peso fijo Q identifica la palabra, pues su paridad indica la primera letra y se puede retirar su contribución. Por (1) de [C271](RELOJES_ENTRANTES.md), Q/3^v<2^(m−v), sumando a lo sumo 2^j en el par número j desde cero. Hay a lo sumo 2^(m−v) palabras por peso. La probabilidad bajo bits de parámetro α=log₃2 es a lo sumo (m+1) max(α,2−2α)^m. Sólo se fijaron doce entradas en la parte posterior a R, lo que cuesta un factor constante. La unión sobre i tiene masa o(1).

Para una previa en i>R, la hoja t cumple F(t)≥(Xᵢ+1)/3 y ν₂(t+1)≤ν₃(Xᵢ+1). Por (2) de C272 se tiene t+1≥2^(R/2)(x+1)/(3(3/2)^m)>s+1. Todas las hojas propias son al menos s.

### Descartar las ventanas largas

Si un lado A comparte una hoja t, alguna de sus dos previas aparece a fecha J≤H+λ(T^H A). Si J≤J₀−2, la fuente común dos pasos después contradice la exclusión ampliada. Si J>J₀−2, la [ventana desde T^H A](VENTANA_EXACTA.md) ya contiene la previa. Así T^H A≥t≥s. Por la fórmula afín y 7N/8≤p, el peso v de A hasta H cumple 2^H<2·3^v. Hay O(2^(βH)) palabras así. Además los primeros L=⌊G/2⌋−2 bits después de H no pueden contener 1101, pues λ(T^H A)>L y cada aparición en posición k implicaría λ(T^H A)≤k+2. Usando bloques disjuntos y la biyección de paridades se obtienen a lo sumo

    O(2^(h−(1−β)H) (15/16)^⌊L/4⌋)

orígenes A. Un mismo A puede aportar más de una previa tardía. Hay O(h) posiciones posibles porque λ(z)=O(log(2z)) por [su recursión](PLAZO_HOJAS.md) y T^H A≤(3/2)^H(A+1). En cada posición se fija un valor de fuente. Para i y peso de x fijos, Xᵢ igual a ese valor determina x, pues 0≤mᵢ<1 en (1) de C271. Se pierde a lo sumo un factor polinómico. Multiplicar por la masa máxima de un entero regular da o(1) ya que R=o(G). Queda una masa positiva de aislados y se obtiene la cuenta.

[Lean parcial](AislamientoCasiAltura.lean) verifica las desigualdades de altura, de ventana y de unicidad del resto. [Axiomas](evidencia_lean_aislamiento_casi_altura.txt). La extensión de C272 y las estimaciones son escritas.

## A263 · Verificación local

En h=11,13,15 y H=⌊2h/3⌋, se recorren ambos lados. Se comprueban las ventanas posteriores a H+2 y H+6 con T^H A≥27N, y la inyección para previas altas idénticas en los orígenes de la zona final con x≡7 módulo 8 y X_H≡11 módulo 16. En h=15 aparecen ocho y cuatro incidencias tardías de ese tipo. Es una prueba de mecanismos con tamaños pequeños. No es el censo de aislados de C273. [Control](control_aislamiento_casi_altura.py) y [evidencia](evidencia_aislamiento_casi_altura.txt).

```sh
lean --version
lean AislamientoCasiAltura.lean
python3 -B control_aislamiento_casi_altura.py --alturas 11 13 15 --extras 2 6
```
