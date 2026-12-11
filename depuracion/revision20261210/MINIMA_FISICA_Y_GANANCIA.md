# Vicuñas. Ordenar las antepasadas por valor o por ganancia

En los enteros positivos, sea T(n)=n/2 para n par y T(n)=(3n+1)/2 para n impar. Para un blanco y y cada origen n que lo alcanza, use su **primera llegada**, tras h pasos de los que r salen de un impar. Su ganancia es G(n,y)=3ʳ/2ʰ. Se admite n=y con h=r=0. Sean Aₖ(y) los primeros k orígenes en orden numérico y Bₖ(y) los primeros k en orden de ganancia decreciente, desempatando por menor origen. Ambas listas conservan el orden. Escribimos a y b para sus respectivos primeros términos.

Para cada k fijo, las dos listas concuerdan salvo en Oₖ(X^(δ−ε)) blancos positivos hasta X, donde δ=H₂(log₃2)=0,9499555271… y ε>0 se puede elegir absoluto. H₂ es la entropía binaria en bits. La prueba combina una separación entre potencias de 2 y 3 con el conteo a dos relojes de Weaver. Ya en el segundo puesto hay un ejemplo exacto de desacuerdo en y=10. Para el primer puesto el censo da coincidencia en 1≤y≤4 000 000. La [reducción a orígenes finitos](GANANCIA_ANTES_DEL_DESCENSO.md) extiende la coincidencia a todos los blancos cuya menor antepasada vale a lo sumo 31 284 487, y a todo blanco con presupuesto de hasta 4097 impares. Fuera de esas garantías, la existencia de una discrepancia de primer puesto sigue abierta aquí.

## Qué trayectorias pueden entrar en las listas

En una llegada se tiene y=Gn+c con c≥0. Toda vuelta de longitud positiva a y tiene c>0 porque atraviesa un impar, y por tanto ganancia estrictamente menor que uno. Para un mismo origen se maximiza G en la primera llegada. Las k duplicaciones 2ʲy, 0≤j<k, garantizan tanto k orígenes de valor ≤2^(k−1)y como k ganancias ≥2^(1−k). Todo origen en cualquiera de las dos listas es ≤2^(k−1)y. En particular el máximo de ganancia existe aunque las órbitas se traten sin plazo.

Ponga F=2^(k−1). Hasta la primera llegada, toda trayectoria de un origen n de cualquiera de las dos listas permanece en z≥n/F. Si z<n/F, los k enteros 2ʲz, 0≤j<k, son menores que n y llegan a y pasando por z. Esto excluye n de Aₖ. La ganancia del tramo de n a z es a lo sumo z/n<1/F. Cada uno de esos k orígenes alcanza y con ganancia por lo menos 1/F veces la del sufijo de z a y. Si en ese recorrido ya visitó y, pasar a su primera llegada sólo aumenta su ganancia. Todos superan estrictamente la ganancia de n, lo cual lo excluye también de Bₖ. Para k=1 basta cortar antes de la primera caída por debajo del propio origen. En el censo se detiene asimismo cada recorrido al repetir un estado. La terminación se comprobó en los intervalos enumerados.

## Coste necesario de una discrepancia

Sea s el mayor número de impares en las primeras llegadas de los orígenes de Aₖ∪Bₖ. A este presupuesto se sigue alcanzando el mínimo a. Sea Mₛ el máximo de ganancia entre las palabras legales con ≤s impares. Una palabra ganadora parte de un entero ≤y/Mₛ, por lo que a≤y/Mₛ. La [separación a presupuesto fijo](ANTEPASADAS_ORDENADAS.md) dice que si 3ygₛ>sMₛ(1+gₛ), dos ganancias distintas ordenan estrictamente los orígenes en sentido inverso. Aquí 1+gₛ es la separación multiplicativa mínima garantizada entre ganancias distintas. Para ganancias iguales ambos criterios desempatan en el mismo sentido. Si los órdenes en la unión coincidieran, las primeras k posiciones de esa unión serían las mismas en ambas listas. Por contraposición, una discrepancia exige

    3a gₛ ≤ s(1+gₛ),    a ≤ s[1+(2s+2)¹⁴]/3.

La segunda cota usa gₛ≥(2s+2)⁻¹⁴ para s≥1; con s=0 ambas listas coinciden. La prueba de la separación y la verificación de su dependencia externa están en la [ficha de listas](ANTEPASADAS_ORDENADAS.md) y la [revisión de Rhin](../cst20260930/revision_rozier_20261016/REVISION.md). En particular una discrepancia exige un coste impar de orden al menos a^(1/15) en alguna de las dos listas cuando a crece.

En el primer puesto, Mₛ es ya el máximo sin límite porque se incluyó la primera llegada de b. El intervalo de la ficha de listas da y/Mₛ−s/3≤a≤b≤y/Mₛ. Si hay discrepancia, se tiene además **0<b−a≤s/3**. Los dos caminos se pueden cortar en el primer sitio común w, conservando a(w)=a y b(w)=b. En efecto, todo origen que alcanza w alcanza también y. Una ganancia estrictamente mejor en w seguiría mejorando en y al añadir el sufijo común, y recortar una vuelta sólo la aumentaría. El mismo argumento preserva el desempate por menor origen. El suelo de b impide w=a<b. Por tanto w=b o hay dos predecesores distintos en w, y en ese caso w≡2 módulo tres. Este criterio permite verificar un posible ejemplo en el primer punto donde se reúnen las dos órbitas.

## Cuántos blancos pueden discrepar

Tome U=2ᴮ con B=⌈log₂(FX)⌉, L=B+⌊B/8⌋. Si todas las primeras llegadas de las dos listas tardan a lo sumo L, entonces s≤L, y la desigualdad anterior obliga a que a≤C(B+1)¹⁵ para alguna constante absoluta C. Todos esos blancos pertenecen a las órbitas de los primeros ⌊C(B+1)¹⁵⌋ enteros.

Si alguna primera llegada tarda más que L, su origen n≤FX≤U conserva el suelo n/F hasta el paso L. Para k=1 la cota (P5) de Weaver limita a O(U^(δ−γ)) las semillas de este tipo, con γ>0 absoluto. Para cada k fijo se aplica el mismo conteo de dos ventanas con margen fijo. En efecto, para un prefijo de h≤L pasos con r impares el producto físico da

    z/n = (3ʳ/2ʰ) · ∏_{i<h, Tⁱ(n) impar} (1+1/(3Tⁱ(n)))
        ≤ (3ʳ/2ʰ) exp(hF/(3n)).

Para n>2FL, el suelo z/n≥1/F implica r≥(log₃2)h−log₃F−1 en h=B y en h=L. La estimación (S37) se aplica con margen dependiente de k y ahorro de potencia independiente de ese margen. Las ≤2FL semillas restantes se añaden directamente. Esta es la misma aplicación por bloques alineados que en la [prueba con dos ventanas](PRESUPUESTO_DE_LAS_ANTEPASADAS.md); se puede tomar [0,U) y añadir U por separado. [Weaver, teorema A y §8, (S37) y (P5)](https://rstation.ai/problems/collatz/papers/28)

En total bastan N=Oₖ(U^(δ−γ)+(B+1)¹⁵) órbitas para cubrir todos los blancos discrepantes de [1,X]. Para cualquier colección de N órbitas completas su unión contiene a lo sumo |T^(B²)([1,U])|+2NB² valores de [1,U]. Para verlo, añada las órbitas por orden. En cada tramo nuevo que termina en una órbita previa se pueden quitar sus últimos B² estados antes de la fusión. Si el propio tramo forma un ciclo nuevo, se conservan los estados del ciclo y se quitan hasta B² estados transitorios anteriores a su entrada. En el conjunto restante T^(B²) es inyectiva, también entre tramos añadidos en distintos momentos. La misma cuenta cubre tramos nuevos infinitos sin repetición. El teorema A de Weaver acota la imagen por O(U^(δ−γ)). Como U≤2FX, al absorber los logaritmos se obtiene la cota anunciada, por ejemplo con ε=γ/2 tras reducir γ para ambas estimaciones. No se impone convergencia ni ley aleatoria a las semillas positivas. La constante y el umbral del ahorro externo son inefectivos en esta prueba. [Weaver, teorema A](https://rstation.ai/problems/collatz/papers/28)

## Conteos exactos y alcance

| Primeros puestos comparados | Blancos | Blancos con órdenes diferentes |
|---|---:|---|
| 1 | 1 a 4 000 000 | 0 |
| 2 | 1 a 2048 | 1, el 10 |
| 3 | 1 a 2048 | 1, el 10 |
| 4 | 1 a 2048 | 2, el 8 y el 10 |

En y=10 el orden físico empieza por 7,9,10 y el de ganancia por 7,10,9. Sus ganancias son respectivamente 81/64, 243/256 y 1 en el orden físico. En y=8, los tres primeros son 3,5,6 en ambos órdenes; para el cuarto gana 8 con ganancia 1 frente a 7 con 243/256. Todo origen n>y tiene G≤y/n<1, de manera que el paso cero en estos ejemplos se compara con todas las llegadas posibles.

Para el primer puesto se recorrieron 8 282 334 llegadas a blancos del intervalo de cuatro millones al cortar en el descenso. Hasta 20 000 se cotejó por separado con órbitas completas. Para las cuatro primeras posiciones se compararon las fracciones exactas en ambos recorridos y se verificó su coincidencia con el comparador entero del primer puesto. El control no utiliza estimaciones de logaritmos en coma flotante. Los resultados de densidad y el coste del desacuerdo tienen prueba escrita. Lean verifica los lemas de intervalo y separación identificados en la ficha previa. El argumento de densidad no está formalizado en Lean. [Cotejo reproducible](cotejar_minima_y_ganancia.py) y [salida](evidencia_minima_y_ganancia.txt).
