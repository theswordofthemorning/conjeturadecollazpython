# Vicuñas. Cuánto protege una potencia de tres

Sea pᵥ la densidad relativa de los impares positivos m con v₃(m)=v≥1 para los que algún 1≤a<m llega al primer paso T(m). El reloj del alumno es ilimitado. Esta densidad existe por el [lema de imagen](VISITAS_SIN_TOPE.md). Se puede fijar además cualquier progresión binaria compatible. **La suma de todos los pᵥ es finita. Para cada v≥166, pᵥ≤1/1000000.** En esa familia, como máximo un candidato por millón en densidad admite visita en el primer sitio. El [coste mínimo](COSTO_PRIMER_PASO.md) garantiza a la vez infinitos candidatos visitados para cada v.

## El primer sitio

Escriba m=3ᵛu, con u unidad ternaria. Un visitante de T(m) debe llegar al punto y=3m+1 y la pendiente necesaria hacia y es >3 para cada palabra finita en enteros suficientemente grandes. El presupuesto exige al menos v+2 impares. Suprima las mitades iniciales del alumno, lo que conserva un visitante menor. Los primeros r=v+1 tramos impares inversos desde y son también legales desde 1. Si su longitud total es S, su ganancia G=3ʳ/2ˢ satisface G≤1, pues en la raíz entera 1 el padre impar Z cumple GZ≤1. Desde el padre de y los dígitos ternarios restantes serían uniformes si u recorriera todos los restos. Restringir u a unidades cuesta a lo sumo un factor 3/2. Los demás tramos deben ganar >3/G. Por la cota cuadrática del primer cruce su medida condicional es ≤G²/6. Sumamos esta cota sobre los prefijos.

Para una raíz positiva w escriba Jᵣ(w) para la suma de G² sobre los r tramos inversos que terminan en un padre impar, contando los caminos legales desde w. Para w=1 se obtiene

    pᵥ ≤ J_(v+1)(1)/6,
    Jᵣ(1) = Σ 9^q / 4^τ · (9/16)^(r−q).

La suma es sobre los Z impares positivos que llegan a 1 por primera vez en τ pasos con q≤r impares. Para q=r=0 sólo interviene 1. Las vueltas después de llegar a 1 son forzosamente 1→2→1. El peso de primera llegada es ≤1/Z² por la fórmula afín. Sumando primero en r≥q se obtiene una serie geométrica por cada Z, dominada en total por (16/7)Σ1/Z². Esto prueba la sumabilidad y pᵥ→0.

Hasta Z≤200000 se verificaron todas las primeras llegadas y q≤141. Los Z mayores contribuyen a lo sumo 1/200000 a Jᵣ. Para r≥141, la parte del censo queda acotada por 2(9/16)^(r−141). Con r=v+1 esto da la millonésima desde v=166. Las cotas individuales calculadas para v=10, 20 y 40 son, respectivamente, 891, 17 y 341 por millón. Son mayorantes, sin presunción de monotonía. [Verificador racional](densidad_por_valoracion.py) · [Evidencia](evidencia_visitas_sin_tope.txt).

## Cualquier tramo inicial fijo de pasos impares

Fije t≥1 y condicione además a m≡−1 mod 2ᵗ. Sea pᵥ,ₜ la densidad relativa que admite un visitante en cualquiera de los t primeros sitios posteriores a m. Entonces Σᵥ pᵥ,ₜ<∞. Aquí se mantiene t fijo al sumar y no se da una millonésima uniforme en t.

En el primer sitio visitado j≤t, la entrada debe ser par. El visitante tarda al menos j pasos porque T(x)+1≤(3/2)(x+1). Tome sus últimos j bits W, con q≤j−1 impares. Su término aditivo B_W en 2ʲTʲ(x)=3ᑫx+B_W es estrictamente menor que 3ʲ−2ʲ, el de j impares. El punto anterior a W es

    w + 3^(j−q)m,       w=(3ʲ−2ʲ−B_W)/3ᑫ.

Sólo sirven los W con w entero positivo. La trayectoria del alumno hasta ese punto necesita una ganancia >3^(j−q) para m suficientemente grande a palabra fija, con igualdad imposible. Por el presupuesto de la rampa contiene al menos r=v+j−q impares. Tras eliminar eventuales mitades iniciales en esa parte, sus r primeros tramos inversos se pueden tomar en la raíz w, pues el punto es congruente a w módulo 3ʳ. Para cada prefijo de ganancia G, la masa de las extensiones es ≤(3/2)G²/3^(2(j−q)). Cuando G ya supera el umbral, esta desigualdad es automática. En caso contrario se obtiene por el primer cruce, pagando otra vez sólo la restricción a unidades. El paso de palabras finitas a enteros con reloj ilimitado usa la cota de visitas tardías.

Para cada w fijo, Σᵣ Jᵣ(w)<∞. Si w es impar, agrupe las visitas de cada origen impar Z a w. En el recorrido el cuadrado de la ganancia es (w/Z)² por el producto de los factores (3x/(3x+1))² en los pasos impares. En cada nueva vuelta a w ese producto se reduce al menos por el factor (3w/(3w+1))². La serie sobre Z queda dominada por una constante de w por Σ1/Z². Si w=2ᵏx con x impar, alargar el camino directo de w hasta x mediante sus k mitades da Jᵣ(w)≤4ᵏJᵣ(x) para r≥1. Termina la prueba sumando en los finitos W y j y usando r=v+j−q. El lema de suma en una raíz suministrada está también en la fuente que inspira este argumento. [Lean Assurance Lab, §5](https://rstation.ai/problems/collatz/papers/229/v1).
