# Un socio menor por comparación de dos pendientes

[Informe](INFORME.md) · [Separación racional](lean/Brecha.lean) · [Criterio de descenso](lean/Precio.lean) · [Borde del piloto](lean/Pequenos.lean) · [Axiomas](evidencia/axiomas.txt)

Se usa T en positivos, con el paso impar (3x+1)/2, incluso tras 1. El peso wⱼ(n) cuenta entradas impares de 0 a j−1. El precio de una ruta de j pasos y peso w es λ=3ʷ/2ʲ. En lo que sigue la palabra de paridad del origen se lee hacia delante. La ruta que trae al visitante m hasta el encuentro se puede buscar hacia atrás.

## Cuándo basta el precio

Si Tʲn=Tᵏm con 0<m, j,k≤8192 y λ(n,j)<λ(m,k), entonces n tiene socio positivo menor en su clase siempre que n≥2²⁶. Esto también vale para **todos** los n=P(t)=212383+589824t. Si n ya descendió antes del encuentro, el testigo puede ser el propio sitio de descenso. Si no, m<n.

1. Poner A=665(j−k)−1054(w−e) y B=4961(j−k)−7863(w−e), con w=wⱼ(n) y e=wₖ(m). Como 7863·665−1054·4961=1, se tiene j−k=7863A−1054B. Para |j−k|<8917 los enteros A,B no pueden tener signos estrictos opuestos. El cociente de precios es

       λ(n,j)/λ(m,k) = (3^4961/2^7863)^A (2^1054/3^665)^B.

   Ambos factores básicos son ≤23999/24000 por cálculo entero. Si el cociente es inferior a 1, A,B son no negativos y uno es positivo. Esto da la misma separación para el cociente. La igualdad de precios requiere otro criterio.
2. Para x≥2²⁶ y b=3·2²⁶ se tiene 2b·T(x)≤3^(x mod 2)(b+1)x. En ausencia de descenso previo de n,

       λ(m,k)m ≤ Tᵏm = Tʲn ≤ λ(n,j)(1+1/b)^j n.

   Se verifica en el núcleo 23999(b+1)^8192 < 24000 b^8192. Resulta m<n.
3. Los índices del piloto t<114 se verifican por caída directa hasta el paso 70 de P. Para t≥114 se cumple la condición de tamaño. El núcleo comprueba los 114 casos sin axiomas adicionales.

El criterio para un horizonte fijo arbitrario H también es válido para todo inicio suficientemente grande en función de H. Para un conjunto finito de relojes hay una separación positiva mínima entre precios desiguales. Basta reemplazar b por tres veces un umbral que haga (1+1/b)^H menor que el inverso del mayor cociente estrictamente menor que uno. Esta observación permite contar densidades a otros horizontes. No da un único umbral válido para todo H.

## Máquina de conteo

Se busca, en cada fecha 16≤j≤H, el mayor precio de cualquier preimagen con hasta D impares del sitio y=Tʲn. Se incluye el precio 1 del mismo sitio. Para mejorar 1, una palabra con e impares ha de tener longitud k con 2ᵏ<3ᵉ. En particular para D=6 basta k≤9. De cada y se retrocede a 2y y, si y≡2 mod 3, también a (2y−1)/3. Al quitar un impar se pierde una cifra ternaria. La posibilidad de cada palabra, y por ello el máximo M_D(c), sólo depende de c=y mod 3ᴰ. Se admite que el último visitante sea múltiplo de tres.

La criba deja vivo el prefijo si en cada fecha λ(n,j)≥M_D(c). Una desigualdad estricta en sentido contrario da un socio según el apartado anterior. Mantener viva una igualdad es conservador. El recuento mide esta criba, sin equiparar supervivencia y ausencia de otro certificado de reunión.

En cada padre r, n=r+589824t y T¹⁶n=Xᵣ(0)+3^(w₁₆+2)t, de pendiente impar y con w₁₆≥11. Las H−16 paridades siguientes se distribuyen uniformemente entre los t módulo 2^(H−16). Cada paso deja dos alzamientos con paridades opuestas, pues se divide por dos y el factor que multiplica la variación es impar. Para los D ensayados la cifra inicial c es fija. Al leer el bit a, queda

    (w,c) → (w+a, (3ᵃc+a)/2 mod 3ᴰ).

La división es modular. D=0 usa un único estado y sólo exige no caer por pendiente. Para un mejor precio 3ᵉ/2ᵏ en c, el mínimo peso permitido en j es e+⌈(j−k)log₃2⌉. En los cálculos se comparan potencias enteras. Los relojes de las tablas son fechas desde n, a diferencia del reloj desde X de G59.

[El primer programa](control/inversas.py) calcula de atrás adelante el número de terminaciones válidas para cada (j,w,c), sumando los dos hijos y poniendo cero en los estados excluidos. [El segundo](control/adelante.cpp) abre las palabras inversas paso a paso y propaga conteos grandes hacia delante, con GMP. Uno califica el precio mediante el número mínimo de impares y el otro compara productos enteros. [El reparto por padres](control/padres.py) sólo necesita consultar la tabla común en j=16.

## Cruce con las reglas anteriores

Para el piloto se reproduce el [perfil del primer paquete](../victus_20261218/METODO.md). En j=30 los signos punto e igual ya están resueltos. Un guion deja ambos lados. Un único lado se decide con el bit de entrada del primer sitio de resto uno módulo tres desde j=30. El signo menor deja pendiente el bit uno, el mayor deja el cero. Si se termina el horizonte sin decidirlo, la mitad de los alzamientos lo deja pendiente. Mientras el resto sea dos, el primer cero produce resto uno y la decisión corresponde al bit siguiente. El caso de una cola infinita de unos tiene densidad cero.

El factor ternario u=3791597/3¹⁴ multiplica todos los recuentos con piloto por el teorema chino del resto. La regla IPP de los 467 casos de j=33 queda incluida desde D=1. En cada uno el peso total es 21 y la preimagen impar da precio 3/2, estrictamente mayor que 3²¹/2³³. Para comparar con el piloto anterior se resta IPP al resultado de D=0. El test de la nueva tabla incluye las comparaciones de precios desde el paso 16, aun antes de clasificar el signo.

## Dos cotas para cualquier horizonte H≥160

Sean V(H) la fracción que pasa la criba directa por precio y μ(H), ν(H) las fracciones que quedan al aplicar además el perfil binario con IPP o con la criba de D impares, respectivamente. Por ahora se omite el factor u en ambas. Al finalizar un prefijo de longitud j−16, el precio inicial λ₀=3¹¹/2¹⁶ queda multiplicado por el precio de la palabra adicional.

[El conteo de prefijos](control/uniforme.py) detiene cada ensayo en su primer éxito entre j=33 y 160. Cada prefijo pesa 2^(16−j). Todos han pasado la criba directa hasta j. Se hacen tres ensayos, calculando los siguientes pesos de éxito.

* p. El perfil o IPP ya descartó la rama y su precio volvió al menos a λ₀.
* g. Se pasó definitivamente el perfil binario y se evitó IPP. La criba inversa ya descartó la rama y su precio volvió al menos a λ₀.
* s. Se pasó definitivamente el perfil binario, se evitó IPP y se siguen pasando los precios de D. El precio actual es al menos λ₀(3/2)ᴰ.

Tras cada éxito se empalma cualquier palabra que pase la criba directa desde λ₀ durante H−j pasos más. Su fracción entre todas las terminaciones es V(H−j+16)≥V(H). En el tercer ensayo el factor extra garantiza todos los tests futuros porque M_D≤(3/2)ᴰ. Los prefijos son disjuntos dentro de cada ensayo y los tres conjuntos prolongados cumplen propiedades incompatibles.

    μ(H) ≤ (1−p) V(H)
    μ(H) − ν(H) ≥ g V(H)
    ν(H) ≥ s V(H)
    s/(1−p) ≤ ν(H)/μ(H) ≤ 1−g/(1−p).

La positividad del denominador se deduce de s>0 y V(H)>0, que admite la continuación de impares. Reponer u deja el cociente inalterado. Para [D=6](evidencia/uniforme6.txt), con redondeo hacia fuera,

    0,02625 < ν(H)/μ(H) < 0,99063.

Se garantiza una ganancia relativa superior al 0,937 % de la brecha anterior para todo H≥160 y a la vez queda más del 2,625 % de esa brecha. La segunda parte descarta que **este test fijo** resuelva por sí solo el piloto en un corte finito. No excluye una prueba con D variable, otras reglas o tiempos individuales. [D=1](evidencia/uniforme1.txt) y [D=3](evidencia/uniforme3.txt) sirven de contraste. Los tres cálculos son externos a Lean.
