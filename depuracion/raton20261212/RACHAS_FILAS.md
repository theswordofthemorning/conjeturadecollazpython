# Una racha inicial arbitraria y las divisiones que siguen

[Mapa de familias](MAPA_FAMILIAS.md) · [Sin racha prescrita](DIVISIONES_FILAS.md) · [Con divisiones consecutivas](MEZCLA_RAMPA.md) · [Código](rachas_filas.py) · [Tabla completa](evidencia_rachas_filas.txt) · [Lean para la 27](RachaVeintisiete.lean)

**Resultado.** Para cada una de las 96 filas hay un mínimo eᵣ de salidas pares que permite algún encuentro interno con una racha inicial larga. La longitud de la racha puede crecer sin límite. El encuentro puede incluir más impares entre las divisiones. Para **cada** longitud exacta u≥3eᵣ hay infinitos índices que consiguen el mínimo. Ningún índice con esa longitud lo mejora bajo la condición de impares descrita abajo.

| Mínimo eᵣ | 2 | 6 | 7 | 10 | 11 | 14 | 15 | 17 | 18 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Filas | 10 | 25 | 12 | 8 | 12 | 16 | 2 | 4 | 3 | 2 | 2 |

La base X da estos casos. La letra z mide la diferencia de exponentes de tres cuando se comparan los dos sitios después del comienzo.

| Fila | 7 | 15 | 27 | 31 | 39 | 43 | 63 | 75 | 79 | 91 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| z elegido | 10 | 9 | 9 | 2 | 11 | 5 | 2 | 5 | 5 | 7 |
| eᵣ | 20 | 18 | 18 | 6 | 21 | 11 | 6 | 11 | 11 | 15 |

## Qué significa para la fila 27

Usamos T(x)=x/2 si es par (E) y (3x+1)/2 si es impar (O). Se parte del quinto sitio P=T⁵(27+96k)=71+243k, k positivo. Sea u el exponente exacto de dos en P+1 y n=(P+1)/2^u. Los relojes de ambos visitantes arrancan tras sus primeros cinco pasos y **el menor puede usar a lo sumo tantos O como el mayor**. El número de E se refiere al mayor.

Para u≥54, con hasta 18 salidas E, la única posibilidad de encuentro con un miembro menor de la misma fila es

    l=(3k−8)/16,     D=3^(u−9)n.

El encuentro ocurre si y sólo si se cumplen las dos condiciones siguientes.

1. D=518351+2^19 v con v entero no negativo.
2. Escribir L=175142+3^11 v=2^a w con w impar. Se requiere 3^a w≡3 módulo 4.

Los relojes **desde los números originales** son 5+u+21+a y 5+u+17+a. Después del quinto sitio se gastan u+3+a y u+2+a salidas O, con 18 y 15 salidas E. Los dos números comparten futuro desde ese sitio. La cuenta incluye todas las repeticiones posibles de la segunda racha.

Para cada u fijo en ese rango, la fracción exacta de índices que lo consiguen es **1/524288** dentro de los que tienen esa u. En efecto, n recorre una clase impar fija módulo 2·243. Por tanto D recorre uniformemente los residuos impares módulo cualquier potencia de dos en densidad natural. La primera condición cuesta 2^(−18). Al condicionarla, v y L son uniformes en cada módulo binario. Para cada a, la mitad de las partes impares w sirven. La cola de a≥B tiene masa 2^(−B), que tiende a cero. Esto también prueba que cada a aporta infinitas soluciones. Quedan abiertos los encuentros de los demás índices fuera del presupuesto.

## 1. Separar el comienzo de las dos colas

En cualquier fila Fᵣ(k)=r+96k, con 1≤r≤96, los quintos sitios son P=p+qk y A=p+ql, con 0≤l<k, p=T⁵(r), q=3^(1+número de O en los cinco pasos de r). Supongamos que P+1=2^u n con n impar y u≥3e. La palabra del mayor tiene t impares y e pares. La del menor tiene s≤t impares y f pares. Poner d=t−s. Sin pares en el recorrido del mayor es imposible una visita por crecimiento máximo. Si hay alguno se tiene t≥u.

Usamos la [corrección D de una palabra](DIVISIONES_FILAS.md#eliminar-la-cota-de-longitud), aquí escrita D(W) o D(V) para distinguirla del parámetro D. La igualdad exige

    A+1+D(V) = (3/2)^d 2^(f−e) (P+1+D(W)).

Como A+1+D(V)≤2^f(A+1), resulta (3/2)^d<2^e y d<2e. Por tanto

    2^f · 2^(u−d−e) 3^d n ≤ A+2^f.

El factor que multiplica a 2^f es al menos dos. Se sigue 2^f≤A. Al sustituir 3^d por 2^d se obtiene 2^(f−e)(P+1)≤2A, de donde f≤e. El miembro izquierdo es múltiplo de 2^f y estrictamente menor que P+1+2^f. Como P+1 también es múltiplo de 2^f, ese miembro es a lo sumo P+1. Se obtiene 3^d≤2^δ con δ=d+e−f. Luego d≤2(e−f). No se ha supuesto 2^e≤q.

Los primeros u pasos del mayor son O. Por eso D(W)≤(2/3)^u(2^e−1)<1. Poner h=u−δ≥3f. Como 3^d≤2^δ, la identidad muestra que

    m=2^h 3^d n−A ≥ 1.

Los relojes totales difieren en δ, por lo que podemos cortar tras u pasos del mayor y h del menor. Queda igual longitud en las dos colas. Durante sus h pasos A sigue las paridades de −m. En magnitud se aplica G(m)=m/2 si es par y (3m−1)/2 si es impar. Sean b los pares de ese tramo y w=Gʰ(m). Poner z=e−f+b. Los sitios al cortar son

    Y=3^u n−1,     X=3^(u−z)n−w.

En efecto h−b+d=u−z. La cola desde Y tiene e pares, la de X tiene e−z. Aplicando la corrección a las dos colas,

    D(cola mayor)=3^z(1−w+D(cola menor)).

Luego w≤2^(e−z)=2^(f−b). Hay h−b≥2f pasos impares antes del corte del menor. La [cota de altura](MEZCLA_RAMPA.md#la-cota-que-fuerza-el-uno) fuerza w=1. Si z=0 entonces b=d=δ=0, m=1 y A=P, excluido. Para z≥1, ahora Y+1=3^z(X+1) y ambos son pares porque n es impar. Cada cola empieza por E, por lo que

    3^z ≤ D(cola mayor) ≤ 2^e−1.

Así hasta e=21 basta considerar z=1,…,13.

## 2. Qué filas permiten cada diferencia z

Para b entre cero y z listar los m que alcanzan 1 por G con exactamente b pasos pares. Empezar por {1}. Para cada nivel invertir un paso par, duplicando cada elemento, y luego invertir cero o más impares por m↦(2m+1)/3 mientras sea entero. Después de duplicar, cada paso impar inverso reduce el valor. El bucle del 1 no añade orígenes. El control independiente usa el autómata de correcciones con b pares, cero pares del otro lado y d=0, para el que la corrección entera es m−1.

Cada m de la lista llega en como máximo 3b pasos, pues si b>0 su último paso viene de 2 y la cota de altura hasta ese 2 da como máximo 2(b−1) impares. Se completa con el bucle del 1 hasta h. Para cada 0≤d≤2(z−b) con 3^d≤2^δ y δ=d+z−b exigir

    2^δ(p+m) ≡ 3^d(p+1) módulo q.                         (1)

Esto es necesario y suficiente para la pertenencia de A=3^d 2^(u−δ)n−m a la clase módulo q. Para la construcción se elige n suficientemente grande. El orden es estricto si 3^d<2^δ. En caso de igualdad d=δ=0 y b=z>0, luego m>1 y también A<P.

## 3. Cómo se deciden las colas

Buscar caminos simultáneos con i y j pasos pares restantes, inicialmente e y e−z. Si i<j se intercambian los dos sitios y se cambia el signo de H. Para i≥j poner g=i−j y definir

    Y+1 = 3^g(X+1)−H,     inicialmente H=0.

La identidad de las correcciones exige −3^g(2^j−1)≤H≤2^i−1. El resto de las transiciones se obtiene sustituyendo T en ambos sitios. Se resta uno al contador correspondiente a cada E.

| H | Pasos desde Y y X | H nuevo antes de intercambiar |
|---|---|---:|
| par | EE | (H+3^g−1)/2 |
| par | OO | 3H/2 |
| impar | EO, g>0 | (H−1)/2 |
| impar | EO, g=0 | 3(H−1)/2 |
| impar | OE | (3H+3^(g+1))/2 |

Cada par permitido determina un siguiente bit del parámetro común D=X inicial+1, pues los coeficientes tras fijar cada prefijo y variar el cociente binario son impares. Para H=0 se omite OO, un bucle que puede reinsertarse. Al empezar la racha tiene longitud exacta u, así que ahí se exige EE. Fuera del bucle, OO repetido aumenta |H| y las otras opciones consumen algún par. La búsqueda termina. Se acepta i=j y H=0, pues desde allí se pueden añadir i pasos EE escogiendo los siguientes bits. Para el mínimo de la tabla no sobran pares.

Una segunda búsqueda ramifica directamente en los bits de D, partiendo de Y=3^z D−1 y X=D−1. Mantiene los dos valores y sus pendientes, sin usar la tabla de transiciones. Poda por los intervalos de las dos correcciones y omite el mismo bucle. Se comparan las dos decisiones hasta el primer éxito de cada z o hasta 21. Los z=12 y 13 no dan encuentro dentro de ese presupuesto. La [tabla](evidencia_rachas_filas.txt) contiene los testigos de los demás z.

Si una cola de longitud K exige D≡c módulo 2^K, basta resolver

    2^u n≡p+1 módulo q,     3^(u−z)n≡c módulo 2^K.

Los módulos son coprimos, los coeficientes son unidades en sus respectivos módulos y c es impar. Hay una progresión infinita de n para cada u≥3e. Esto prueba la existencia en todas esas longitudes. El mínimo combina (1) y el menor coste de las colas entre los z posibles.

## 4. Unicidad y repeticiones en la 27

Para p=71, q=243, e≤18 sólo intervienen z≤11. La condición (1) falla hasta z=8. Para z=9 da únicamente b=6, m=64, d=1 y δ=4. Los z=10 y 11 necesitan al menos 20 y 21 pares. Así A=3(P+1)/16−64, equivalente al índice indicado al principio.

Con i=18, j=9, la búsqueda exhaustiva da una ruta al suprimir los bucles OO. Sólo hay bucles en los instantes 0 y 19. El inicial está excluido por la longitud exacta. Las palabras hasta el paso 19 son

    EEOOEEEEEEEEEEEEEEE
    EOOOEOOOOEOOEOOEOEE

La primera fija D≡518351 módulo 2^19. Al sustituir D=518351+2^19 v se llega respectivamente a L−1 y 3L−1. En ese punto se recorren a pasos OO hasta que ambos son pares. Para terminar con EO en el mayor y EE en el menor es preciso y suficiente 3^a w≡3 módulo 4. En efecto, si 3^a w=4c+3, los sitios son 4c+2 y 12c+8, y ambos llegan a 3c+2. Así se recuperan todas las repeticiones.

## Reproducción

Usar Lean 4.32.2 en este directorio tras preparar los módulos del [mapa](MAPA_FAMILIAS.md#reproducción) con LEAN_PATH apuntando al directorio de los objetos compilados.

```sh
lean --version
lean -o "$LEAN_PATH/UnPasoMas.olean" UnPasoMas.lean
lean -o "$LEAN_PATH/InicioTernario.olean" InicioTernario.lean
lean MezclaRampa.lean
lean RachaVeintisiete.lean
python3 -B mezcla_rampa.py 48 8
python3 -B divisiones_filas.py 4
python3 -B rachas_filas.py 21
```

`MezclaRampa.visitantes` verifica la exclusión en la rampa consecutiva. `RachaVeintisiete.encuentro` verifica el orden, la igualdad y los recuentos de impares dados los parámetros de la 27, incluso para repeticiones arbitrarias. En Lean u se escribe como u′+10. Ambos `#print axioms` dan sólo propext, Classical.choice y Quot.sound. La reducción para colas mezcladas, el conteo de rutas y la densidad usan prueba escrita y cálculos exactos. Su formalización queda pendiente. Los controles sobre miembros concretos son adicionales a esas pruebas.
