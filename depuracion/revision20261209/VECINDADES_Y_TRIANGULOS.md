# Vicuñas. Vecinos a distancia, fronteras de carga y triángulos de Cerdá

*Manadas de vecinas en territorios contiguos.*

## Dos tramos largos que se tocan

En I=[Y,cY), con c>1 fijo y b=log₂Y, etiquetamos los enteros positivos por la carga λ=E−2O de primera llegada a 1 en el mapa abreviado T, o por ⋆ si no llegan. Una pieza es aquí un tramo maximal **de cualquier etiqueta**, incluido ⋆, recortado a I. Sea F el número de fronteras interiores, F_d las fronteras con al menos d enteros de su pieza a cada lado, y D_d el número de x tales que x,x+d∈I tienen etiquetas diferentes. Para todo entero d≥1, sin hipótesis sobre el mapa,

    d F_d ≤ D_d.

En efecto, si x₀ es el último entero de la pieza izquierda, los d comienzos entre x₀−d+1 y x₀ inclusive dan extremos distintos de etiqueta. El intervalo de cada par atraviesa exactamente esa frontera. Por eso los conjuntos de pares asociados a dos fronteras son disjuntos. Los bordes recortados satisfacen la misma prueba. Vale también después de aplicar a las etiquetas una misma función, por ejemplo el indicador de un umbral.

Para pasar al límite usamos la cota de fusión equilibrada de Leen para un desplazamiento d, que Petojević y Tamura extienden a otros mapas. A profundidad t hay a lo sumo C·2ᵗ√((1+ln(2+d))/(t+1)) restos malos módulo 2ᵗ. Un par fusionado tiene etiquetas iguales: si entra en la cuenca, el ciclo abreviado desde 1 tiene carga total cero, de modo que prolongar la trayectoria conserva la regla de carga hasta el encuentro. Tomando t=⌊log₂Y⌋−1 se evita incluso una primera llegada antes del horizonte, pues Tᵗ(x)≥x/2ᵗ. Cada resto aparece O_c(1) veces. Con la ley débil de la carga, el [conteo de piezas en una banda](LONGITUDES_PIEZAS.md) garantiza F≥c₁Y/√b para Y grande. En consecuencia, uniformemente para d≥1,

    F_d/F ≤ C_c √(1+ln(2+d))/d.

La constante también puede depender de la ley de carga. Si se escoge una frontera uniformemente, la probabilidad de que *ambas* piezas contiguas midan al menos d tiende a cero al aumentar d, uniformemente en las ventanas suficientemente grandes. Cada frontera restante toca una pieza corta y cada pieza corta toca a lo sumo dos fronteras. Para todo ε>0 hay un entero d fijo tal que, para todo Y suficientemente grande, al menos la fracción 1/2−ε de las piezas mide menos de d. Aquí se cuentan todos los tramos, incluidos los de ⋆; el resultado para tramos terminantes solos bajo h=1 aún requeriría controlar cuántos tramos ocupa cualquier conjunto de densidad cero. La cota tampoco determina la mediana exacta. En [2¹⁸,2¹⁹) sólo seis de las 136628 fronteras tienen ocho enteros de su pieza a cada lado, y ninguna llega a dieciséis. Son conteos finitos. [Leen, teorema 2.11](https://doi.org/10.5281/zenodo.23268751). [Petojević y Tamura, teorema 13.19 y observación 12.14](https://arxiv.org/pdf/2611.39424).

**Qué observaría una ventana móvil.** Para n uniforme en I, tome los H≥1 enteros desde n hasta n+H−1, incluso si se sale de I. La fracción esperada que difiere de la etiqueta de n es O_c(√((1+ln(2+H))/b)), promediando la cota de cada desplazamiento. Si ln H=o(ln Y), esa fracción converge a cero en probabilidad por Markov. Vale incluso para la huella conjunta (Tᵗ(n), Oₜ(n)) a un mismo tiempo t=⌊log₂Y⌋−1, ya que coincidir en esa huella es exactamente la fusión equilibrada. Aunque casi todos los sitios coincidan, pueden quedar interrupciones entre ellos. Aquí H puede crecer mucho más rápido que √b.

## Dos leyes para los triángulos

Cerdá usa a≥0 con a≡0,4 mod 6. Pone r*=1 si a≡0 mod 4 y r*=2 en otro caso, Q=3^(r*+1)(a+1) y H_j=(Q·9ʲ−1)/4. El lema 6.2 afirma que los H_j, para 0≤j<2^(N−1), recorren exactamente los residuos de la paridad de H₀ módulo 2ᴺ. Es consecuencia de v₂(H_j−H_k)=1+v₂(j−k), que también se obtiene al factorizar 9^(j−k)−1. Sea p_N(a) la fracción de esos índices para los que H_j y H_{j+1}=9H_j+2 tienen el mismo certificado de la §8.4 a profundidad N. [Cerdá Bennassar, lemas 6.2 y 8.2, proposición 7.2 y teorema 8.5](https://doi.org/10.5281/zenodo.24944215).

Si Tᴺ(H)=y y Tᴺ(9H+2)=z, con u y v pasos impares, los dos certificados coinciden exactamente cuando y=z y u=v+2. En efecto sus primeras coordenadas son 2j+u y 2(j+1)+v; fijada su igualdad, las segundas coordenadas son iguales si y sólo si coinciden los dos valores finales, por la fórmula (7) y la expresión de la §7.1. Equivale a la absorción de una pareja en estado afín inicial (2,2): el segundo punto es 3² veces el primero más 2 y empieza con dos impares de ventaja. Al dar un paso:

| H | Nuevo primer punto X | Nuevo segundo punto | Estado (nivel, desplazamiento) |
|---|---|---|---|
| 2w | w | 9w+1 | (2,+1) |
| 2w+1 | 3w+2 | 27w+17=9(3w+2)−1 | (2,−1) |

Entre las clases iniciales de la paridad fijada, w recorre todos los residuos módulo 2^(N−1). También los recorre 3w+2, pues 3 es impar. Al seguir el algoritmo de la pareja, se intercambia la orientación al cruzar el nivel cero según el núcleo de Leen. Para N≥1 se obtiene la **igualdad finita exacta**

    1−p_N(a) = P_(2,δ)(A>N−1),    δ=+1 si H₀ es par, −1 si H₀ es impar.

La probabilidad significa conteo uniforme de palabras binarias, sin ninguna hipótesis de terminación. Esto reduce **todos** los triángulos a dos curvas finitas. Para N=16, de 32768 clases por paridad, coinciden 3829 si H₀ es par y 3053 si es impar. Reducir Q módulo 8 da H₀ par si a≡0,2 mod 8 e impar si a≡4,6 mod 8. Los representantes a=0 y a=4 realizan respectivamente los dos casos.

Por el teorema 7.2 de Leen, la fórmula da un equivalente para la fracción sin certificado vecino:

    √N (1−p_N(a)) → (2/√π) h_cap(2,δ),     h_cap(2,δ)=2+E_(2,δ)[M].

M cuenta las futuras salidas impares desde el nivel cero de la pareja. El límite es positivo y finito. Con la cota D_N(a)≥(1+p_N(a))/2 de Cerdá, limsup √N(1−D_N(a))≤h_cap(2,δ)/√π. D_N(a) es la proporción de filas que su método permite descartar como periódicas en densidad; este último resultado es una cota superior para el defecto de su certificado global. Las dos curvas ya difieren a N=6. Un [cálculo posterior de la diferencia](BRECHA_TRIANGULOS.md) separa también las constantes límite. [Leen, teorema 7.2](https://doi.org/10.5281/zenodo.23268751).

**Filas periódicas en un bloque concreto.** Para R índices de filas consecutivos de un mismo triángulo (índices positivos), sea P(a,i,R) su número de filas periódicas, con i el índice inicial. Para δ fijado por el triángulo,

    limsup_{R→∞} sup_{a con ese δ, i≥1} [√log₂R · P(a,i,R)/R] ≤ h_cap(2,δ)/√π.

En efecto, tras quitar a lo sumo dos filas extremas quedan m parejas completas de Cerdá, con m=R/2+O(1). Sus terminales llegan en dos pasos comunes a sus respectivos H_j. Dos parejas vecinas con certificados iguales tienen el mismo valor tras N pasos más. En cada cadena de parejas enlazadas todos los terminales distintos confluyen al mismo tiempo y, por la inyectividad de la iteración sobre los puntos periódicos, a lo sumo uno es periódico. Toda fila periódica tiene terminal periódico por el lema 2.2 de Cerdá. Hay a lo sumo uno más el número de enlaces fallidos de las m−1 comparaciones. Para cualquier N≥2, los fallos forman un conjunto periódico de índices de período L=2^(N−1) y proporción exacta 1−p_N(a). En cualquier intervalo de m−1 índices su cuenta es ≤(m−1+L)(1−p_N(a)). Se obtiene así la cota finita P(a,i,R)≤3+(m−1+L)(1−p_N(a)) cuando m≥1. Tome N=⌊log₂R−log₂(log₂R)⌋. Entonces L=o(R) y N/log₂R→1, lo que prueba el límite uniformemente en el origen y en el triángulo de la paridad indicada. El tamaño R cuenta filas, no el valor de sus terminales, que crece exponencialmente en el índice. El resultado permite todavía filas periódicas aisladas.

Ladin estima E_(0,1)[M]≈9,9805 y κ≈11,262 con simulación y extrapolación. Este κ es el de enteros adyacentes sin condición inicial. Las capacidades de las dos filas anteriores requieren iniciar en (2,+1) y (2,−1). En nuestro [resultado sobre medias](LONGITUDES_PIEZAS.md), usar la estimación de κ daría 1/κ≈0,0888 como multiplicador *estimado* de h·∫_Jφ en la cota inferior. El error estadístico publicado no certifica el sesgo de extrapolación. Reprodujimos exactamente su referencia finita P_(0,1)(A>14)=10254/16384 con dos métodos. Su segundo preprint trata otros módulos primos y potencias de primo. [Ladin, §4](https://doi.org/10.5281/zenodo.24901908). [Segundo preprint](https://doi.org/10.5281/zenodo.24910598).

El [verificador](verificar_vecindades.py) coteja el conteo directo de ambos componentes del certificado con el recuento por estados para seis triángulos hasta N=16. Verifica la desigualdad de fronteras en todas las palabras de tres etiquetas de longitud hasta ocho y en la octava de 18 bits. [Lean](LongitudesPiezas.lean) cubre la aritmética del primer paso y la disjunción de los índices que cruzan dos fronteras espaciadas. Las aplicaciones asintóticas son pruebas escritas que importan los resultados de los preprints.

Las [cotas de capacidad](COTAS_CAPACIDADES.md) y el [reanálisis del piloto](MUESTREO_CAPACIDADES.md) cuantifican los dos casos y distinguen el error por plazo de la incertidumbre de muestreo.
