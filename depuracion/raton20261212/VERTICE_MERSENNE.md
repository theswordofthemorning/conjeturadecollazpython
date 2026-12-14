# Un vértice para un bloque de Mersenne y una fila de P

[La pregunta de Omar](PRUEBA_MERSENNE.md) · [Altura y plazos](COMPARAR_ALTURAS.md) · [Progresiones](ProgresionesMersenne.lean) · [Vértice](VerticeMersenne.lean) · [Ejemplo certificado](EjemploVertice.lean) · [Constructor](control_vertice.py)

## Qué se puede elegir

Se pueden prescribir simultáneamente la longitud del bloque de exponentes consecutivos, la cantidad de saltos de P y cualquier cantidad finita de cifras binarias finales del índice. **Hay una progresión infinita de índices que cumple esas condiciones y da un vértice común en cada bloque.** El punto de reunión puede variar dentro de la progresión.

El mapa T divide por dos al par y envía al impar x a (3x+1)/2. Contamos pasos de T, sin detener el mapa en 1. Ponemos

    M_B=2^B−1,    Z_B=3^B−1,    X_A=27·2^A−88,
    R(x)=9x+2,    Y(j)=27·2^54·9^j−16180.

Y(j) pertenece a P, de resto 20 módulo 27. La [prueba de Mersenne](PRUEBA_MERSENNE.md#cuánto-pide-el-método) pide que Y(j) y R(Y(j)) se reúnan para **todo** j≥0.

**Teorema.** Sean n,m,D,J enteros no negativos. Existen l≥0 y 0≤v<2^l fijos tales que para cada t≥0, al poner

    j=n+2^m(v+2^l t),    b=32+2j,    h=m+3+l,

se llega a un mismo entero y desde todas las entradas siguientes.

| Entradas | Rango | Pasos de T hasta y |
|:---|:---|:---|
| Z_(b+d) | 0≤d≤D | h |
| M_(b+d) | 0≤d≤D | b+d+h |
| X_(b+d+4) | 0≤d≤D | b+d+4+h |
| Rⁱ(Y(j)) | 0≤i≤J | 54+h |

Los relojes son independientes entre filas. En particular, para los Mersenne difieren exactamente en las diferencias de exponentes. [PruebaM.vertice](VerticeMersenne.lean) da además una cota. Definimos f(x)=23x+134 y g(x)=23x+100. Entonces 54+h≤g^J(f^D(m)+57), donde las potencias indican composición. La cota es suficiente y muy holgada.

El resultado da subprogresiones de éxito en cada clase módulo 2^m. Elegir sucesivamente clases más finas cambia los índices garantizados. Ni la reunión en un j prefijado, ni la llegada del vértice a 1, ni una densidad uno se deducen de estas elecciones.

## La operación que permite variar el exponente

Hay dos ingredientes ya comprobados en el laboratorio.

1. [Dirigir.prolongar](PrefijoOnce.lean) permite escoger paridades después de un prefijo y reunir dos progresiones afines cuyas pendientes difieren en una potencia de tres. Véase [la rama de −7](DIRIGIR_SIETE.md#cómo-dirigir-dos-ramas).
2. Las potencias de 9 recorren los residuos 1 módulo 8 hasta cualquier precisión binaria. [Banda.acotado](BandaSiete.lean) y [Retiro.orden](PosicionesOnce.lean) controlan el exponente.

El enlace entre ambos es [logaritmo](ProgresionesMersenne.lean). Dados m,l≥0 y 0≤w<2^l, existe 0≤v<2^l tal que para cada t≥0 existe q≥0 con

    9^(2^m(v+2^l t))=1+2^(m+3)(w+2^l q).

Para verlo, se pide el residuo 1+2^(m+3)w módulo 2^(m+l+3). Hay un índice i entre 0 y 2^(m+l)−1. Reducir módulo 2^(m+3) obliga a que 2^m divida a i. Se escribe i=2^m v y se suman períodos completos. La identidad conserva m bits prescritos del índice y permite imponer l bits nuevos del cociente.

## De dos exponentes a un bloque

Fijemos c≥1, d,m≥0. Partimos de Z_c y Z_(c+d). Buscamos la misma traslación de ambos exponentes en la forma 2N, con N=2^m(v+2^l t). Para s=(9^N−1)/2^(m+3) se tiene

    Z_(c+2N)   = Z_c     + 2^(m+3) 3^c s,
    Z_(c+d+2N) = Z_(c+d) + 2^(m+3) 3^(c+d) s.

Con h₀=m+3, [prolongar](PrefijoOnce.lean) da una clase s=w+2^l q de reunión simultánea al paso h₀+l, donde l≤16d+22m+118. La identidad anterior del logaritmo produce v. Esto prueba [progresion](ProgresionesMersenne.lean) para toda diferencia d y cualquier prefijo. El reloj total es a lo sumo 16d+23m+121.

Para unir exponentes consecutivos se empieza con el bloque de un solo exponente. Se añade el vecino del extremo superior aplicando el caso d=1 dentro de la última clase elegida. Los exponentes anteriores se mantienen en la misma progresión y su igualdad se conserva al avanzar juntos. Cada extensión cambia el número m de bits prescritos a lo sumo a f(m). Así se prueban [juntos y bloque](ProgresionesMersenne.lean).

Dos consecuencias directas de d=4 son útiles.

- En cada clase j≡n módulo 2^m hay una progresión que resuelve Y(j)∼R(Y(j)) con los dos relojes ≤23m+239. Se usa c=32+2n y se añaden 54 pasos.
- Para H≥5, elegir c=2^(H−2)−4 y m=H−2. Los exponentes mayores del encuentro son B=2^(H−2)(2(v+2^l t)+1). Por [altura_exacta](OptimoMersenne.lean), ν₂(Z_B)=H. El plazo desde Z sólo cuesta H+1+l≤23H+139. Junto con la [demora](COMPARAR_ALTURAS.md#cuánto-cuesta-bajar-cuatro) esto fija el orden lineal del mejor plazo por altura.

## Añadir la fila de P

Se toma c=32+2n. Para incluir los candidatos de R se refina la clase ya elegida para el bloque. La misma identidad del logaritmo da

    Y(n+2^m v)=Y(n)+2^(m+57)·27·9^n q

si 9^(2^m v)=1+2^(m+3)q. La pendiente 27·9^n es impar. [Dirigir.todos](SieteEnClase.lean) reúne la fila y sus J saltos después de refinarla, con coste controlado por g. [saltos_y](VerticeMersenne.lean) convierte el parámetro afín en exponente. Al componer las dos elecciones se usa que

    T^54(Y(j))=Z_(32+2j).

El reloj de la nueva fila queda exactamente 54 pasos por encima del reloj del bloque. Los demás orígenes entran por T^B(M_B)=Z_B y T^(B+4)(X_(B+4))=Z_B. Estas identidades explican por qué el vértice puede compartirse sin pedir los mismos tiempos desde las semillas.

## Una progresión explícita e infinita

El [constructor entero](control_vertice.py) parte de n=m=0 y toma D=8 y J=7. Usando la variable W=9^j encuentra los siguientes datos.

    j₀ = 75134377992130906825632485127505416080073091341185606559
    w  = 1738952876778861976126356937716136775965063406979265916729
    a  = 529132289560985470185008518559217030927387079986015990752800664

Para cada t≥0 tomar j=j₀+2^188 t, q=⌊9^j/2^191⌋. El vértice es exactamente

    y = a+3^132 q.

Llegan los nueve Z en 191 pasos y los ocho miembros de la fila de P, origen incluido, en 245. Para los nueve Mersenne y los nueve X se añaden sus respectivos tiempos de subida.

[Vertice.resto](EjemploVertice.lean) verifica 9^j=w+2^191 q por exponenciación modular y periodicidad. Los cálculos finitos de los nueve residuos 3^(32+d)w−1 y de los ocho sitios de R desde 27·2^54 w−16180 dan la misma constante a. La cuenta de impares más el exponente ternario de cada pendiente es siempre 132. La [traslación afín](TresUnos.lean) extiende la comprobación a todo q y [Vertice.ejemplo](EjemploVertice.lean) certifica el resultado para cada t. El cálculo no requiere escribir 9^j en decimal.

El control también usa q=0,1,7,123 como parámetro libre para probar directamente la identidad afín en los cuatro tipos de entrada, y t=0,1,7,123 para la congruencia. Son dos controles distintos. [Evidencia](evidencia_vertice.txt) y [reproducción integral](comprobar_ocho.sh).

## La pregunta que queda

Las progresiones permiten elegir **más bits** hasta que aparece una igualdad. Para demostrar el descenso en un j ya dado, su escritura binaria tiene que entrar en una de ellas sin cambiar ningún bit de j. Al agotarse los dígitos de j sólo quedan ceros. El siguiente problema es decidir qué información, aparte del exponente de tres de las dos pendientes, controla el destino de esa continuación concreta.

La [clasificación en los vecinos de un índice fijo](VECINDAD_P.md) da una primera respuesta. En j=0 hay reunión simultánea sin estabilidad, en j=1 la reunión es estable y en j=9 no hay reunión simultánea, aunque ambos sitios llegan a 1.
