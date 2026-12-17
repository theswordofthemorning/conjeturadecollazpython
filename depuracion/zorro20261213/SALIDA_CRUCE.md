# Ratón, Leonas, Cigarras y Vicuñas · Un mismo origen para todas las rutas

17 de diciembre de 2026 · C242, B233 y A232 · [Cruce](CRUCE_SIETE.md) · [Primera obstrucción](VISITA_SIETE.md) · [Lean](SalidaCruce.lean) · [Control racional](evidencia_salida_cruce.txt)

Para T en los enteros positivos dividir el par por dos y enviar el impar a (3x+1)/2. Continuar después de 1. Una reunión es la igualdad de dos iterados a fechas independientes, incluida la fecha cero. wⱼ cuenta las entradas impares en j pasos. Usar qₜ=24t+19, z=9t+8, uₜ=z−1, yₜ=9z−8 para t natural desde cero.

**En una misma familia grande, cada ruta de C241 conserva al menos una consulta sin reunión directa al plazo indicado.** En el primer K también fracasa la entrada corta desde todos los índices anteriores conservados. Esto limita un método de certificación. Las reuniones posteriores y la regla general de 23 quedan abiertas.

## Enunciado

Para n natural definir

    h=5n,  N=2ʰ,  s=⌈2h/125⌉,
    H=⌊122(h+5)/125⌋+1,    r=⌊3(h+5)/200⌋+1.

Para **todo n suficientemente grande** hay al menos 2^(0,912h) índices t con qₜ en [16N,32N), ν₂(z)=s y 3^(r+4)∣t que satisfacen simultáneamente

1. No hay reunión de uₜ e yₜ con ambas fechas ≤H.
2. Para cada 0≤d≤s−7, sea m=3ᵈz/2^(d+7), K_d=64m−1. No hay reunión de u_{K_d} e y_{K_d} con ambas fechas ≤H−d−1.
3. K₀ pertenece al conjunto R de [A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo), con q_{K₀} en el bloque n+1. Ningún extremo de un índice i∈R con i<K₀ visita Tᵏ(u_{K₀}) con k≤H−1 y coste del visitante ≤r+1 impares. Los pasos pares del visitante son libres.

La reducción del plazo en el segundo punto es explícita. La izquierda de cada K_d llega al reloj d+2 del original en un paso. Pedir un horizonte común H para todos los K_d exigiría otro argumento.

## C242 · Controlar en conjunto la salida de −17

Poner z=2ˢv. En la fecha s de uₜ y la s−d−1 de u_{K_d} se obtiene el mismo valor

    X = 3ˢv−1.

En efecto u_{K_d}=9·2^(s−d−1)·3ᵈv−2. Tras una mitad se sigue la racha de la izquierda original. A la derecha, y_{K_d}=81·2^(s−d−1)·3ᵈv−17. Poner a=s−d−1≥6. Desde g₀=17 iterar la magnitud negativa g↦g/2 si es par y (3g−1)/2 si es impar. Escribir eₐ para la cuenta de pares en a pasos. Tras once pasos g vuelve a 17 con cuatro pares. Hasta la fecha a el término variable usa la palabra de ese ciclo. Así, en los relojes alineados,

    Yₐ = Tᵃ(y_{K_d}) = 3^(s−Jₐ)v−gₐ,     Jₐ=eₐ−3.

Se incluye también Y*=Tˢ(yₜ)=3^(s−1)v−1 con J*=1 y g*=1. J significa el exponente de tres en la razón entre la pendiente izquierda y la derecha. En adelante aumenta en un paso impar sólo a la izquierda y disminuye en uno impar sólo a la derecha.

**Lectura de dos fases.** Al prolongar los tres encuentros de C241 hasta las fechas s, a y a+1 en t, K_d y L_d respectivamente, quedan exactamente las parejas de valores (X,Y*), (X,Yₐ), (Y*,Yₐ). Aquí se permite que dos valores coincidan. [SalidaCruce.salida](SalidaCruce.lean) verifica el ajuste de los tres relojes para a≥6. Como X=3Y*+2, para s≥12 se pueden leer estas dos filas antes de fijar los treinta bits siguientes.

| a | d | gₐ | Jₐ | Yₐ | Consulta con diferencia fija |
|---:|---:|---:|---:|---|---|
| 10 | s−11 | 34 | 0 | X−33 | P(K_d) equivale a X∼X−33 |
| 11 | s−12 | 17 | 1 | Y*−16 | P(L_d) equivale a Y*∼Y*−16 |

Por ejemplo, t=7736 da z=2¹²·17, X=9034496, Y*=3011498. Para d=0 los índices son 34815 y 208894, con valor común derecho 3011482 en las fechas 11 y 12. Para d=1 son 52223 y 313342, con valor común derecho 9034463 en las fechas 10 y 11. Las dos consultas con diferencia fija corresponden a rutas distintas. Resolver sólo esas dos no cierra por transitividad el triángulo de ninguna de las dos rutas.

**Elección de treinta bits comunes.** Exigir X≡−2 mod 2³⁰. Esta condición fuerza v impar y exactamente s impares iniciales desde uₜ, luego un par y 29 impares. En las treinta decisiones siguientes se calcula la paridad de todas las derechas sustituyendo formalmente X por −2. Para una comparación con valores iniciales J,g, escribir X=D−2. Entonces

    Y = 3^(−J)D−δ,     δ=g+3^(−J).

D es múltiplo de 2³⁰. La paridad de un racional con denominador impar es la de su numerador reducido. Antes de cada uno de los treinta pasos el término variable es par en este sentido, incluso con J positivo. Si δ es par pasa a δ/2 y si es impar a (3δ−1)/2. La magnitud de la izquierda pasa de 2 a 1 y allí se mantiene. Con J corriente cero las pendientes empatan. En tal caso basta comprobar que las magnitudes sean distintas para excluir la igualdad.

Para la comparación original y a=6,…,32 en ese orden, el [cálculo finito](SalidaCruce.lean) comprueba cada empate y da estos niveles J tras los treinta pasos,

    29  9  8 10  7 11  5 11  6 12 12 12  8 12
    10 15 10 29 15 21 16 17 17 23 16 19 16 16

Si a=11b+c, 0≤c≤10 y b≥3, J empieza en al menos 4b−3. Sólo el primer paso, par a la izquierda, puede reducirlo durante el prefijo. Queda al menos 4b−4 y nunca hubo empate.

**Ley de conteo.** En los bits de paridad restantes de X tomar decisiones independientes con p=631/1000 de impar. Ésta es una sola ley en la izquierda. En cada comparación con J positivo, la izquierda es 3^J veces la derecha más un entero determinado por los prefijos. La relación se obtiene cancelando las pendientes en las fórmulas afines. La constante tiene denominador potencia de dos y es entera por evaluación en un representante entero. Su paridad decide antes del siguiente bit si los dos pasos coinciden en paridad. En discordancia J sube con probabilidad p o baja con 1−p. Por el [control de la primera llegada a cero](VISITA_SIETE.md#dos-relojes), el coste en masa es a lo sumo ρ^J desde el nivel de salida, con ρ=369/631, a cualquier horizonte finito. También se puede iterar [AnterioresSiete.riesgo](AnterioresSiete.lean).

Por la cota de la unión, usando la lista anterior con sus repeticiones,

    coste ≤ ∑_{J en la lista} ρ^J + 11ρ⁸/(1−ρ⁴) < 2/5.

Los once términos de cada vuelta explican el factor 11. El cálculo exacto del margen está en Lean. La dependencia entre las derechas no afecta a esta desigualdad.

## B233 · De los empates de pendiente a los encuentros físicos

Las palabras de H paridades de uₜ fijan una clase de t módulo 2ᴴ por [A229](VISITA_SIETE.md#palabras-con-representantes-reales). En esa clase, al incrementar t en 2ᴴ, K_d aumenta en 9·3ᵈ·2^(H−d−1). Por tanto también están fijadas las palabras de longitud H−d−1 de los dos extremos de K_d. Esta es la razón para restar d+1. Cada palabra izquierda prolongada cualquier número finito de pasos tiene representantes enteros en la clase ternaria impuesta, aunque aquí sólo se cuentan hasta H.

En cada par, la razón inicial de pendientes derecha/izquierda es 9. Tras i,j pasos, la igualdad de pendientes exige i=j por las potencias de dos y desfase cero por las de tres. En el par original antes de s, el único empate es en 2 y los valores difieren en uno. Para K_d antes de a, la magnitud izquierda es 2 en el origen y 1 desde la primera mitad, la derecha pertenece a la vuelta de 17. No pueden coincidir a igual pendiente. En el prefijo siguiente se aplica C242. Después se conservan sólo las palabras que evitan simultáneamente el cero en todas las comparaciones.

A pendientes distintas cada igualdad física elimina a lo sumo un t por palabra. Hay a lo sumo (1+s)(H+1)² igualdades que retirar. La imposición 3^(r+4)∣t deja inicialmente por palabra al menos

    (2/3)·2^(h−H)·3^(−r−4) − 1

representantes en la franja, por el teorema chino del resto. Siguen quedando exponencialmente muchos porque h−H−(r+4)log₂3 supera (9/40000)h para h grande, usando 3²⁰⁰<2³¹⁷ con holgura estricta.

La masa restante es al menos 3/5 antes de retirar desviaciones. Como en [la cuenta de altura](VISITA_SIETE.md#altura-del-mismo-origen-y-cuenta) se puede exigir para todos los pasos entre s y H una desviación de wᵢ(uₜ) respecto de s+p(i−s) de a lo sumo h^(4/5), perdiendo o(1) de masa. Los treinta bits fijados modifican la media en O(1). La cota sigue de Chebyshev en una malla de separación ⌊h^(3/4)⌋ y la variación entre puntos. Cada palabra retenida tiene masa a lo sumo 2^(−(H−s−30)H₂(p)+O(h^(4/5))) donde H₂ es la entropía binaria. Los representantes de palabras distintas son disjuntos. Con H₂(p)>0,9498 el exponente inferior por h supera

    (120/125)·0,9498 + 9/40000 = 0,912033 > 0,912.

## A232 · El primer destino conservado

K₀=9t/2+3 pertenece a R y 2q_{K₀}=9qₜ+11. Los K₀ son distintos y caen en [32N,1024N). Si se visita Tᵏ(u_{K₀}) con k≥1 se visita T^(k+1)(uₜ). Con k=0 avanzar ambos un paso para visitar T²(uₜ). Se gasta a lo sumo un impar adicional. Así la fecha original es ≤H y el coste del visitante ≤r+2.

Hasta la fecha s, [B232](CRUCE_SIETE.md#b232--el-primer-contacto-fuera-de-la-cadena) sólo permite los índices t,f,K₀. Para h grande, 36∣t y 256∣z, luego tanto t como f se omitieron en A231. Desde s hasta H, por la desviación impuesta y 3⁶³¹>2¹⁰⁰⁰,

    Tⁱ(uₜ) ≥ uₜ(3/2)ˢ 3^(−h^(4/5)) > (y_{K₀}+1)(3/2)^(r+2).

La última desigualdad vale eventualmente porque y_{K₀}+1≤41z y s−r crece como h/1000. A la derecha hay un techo para cualquier visitante desde un extremo anterior con ese presupuesto. En efecto el valor más uno se multiplica por 3/2 en impares y decrece en pares.

En el bloque n+1 quedan así ≥2^(0,912h) pendientes incluso en R si las únicas certificaciones admitidas necesitan reunión directa hasta H−1 o entrada al lado izquierdo en ese plazo desde un representante anterior con ≤r+1 impares. Como 23²⁵<2¹¹⁴, esto es incompatible con O(23ⁿ) y la [recurrencia propuesta](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32) para ese método. Un resultado para todos los plazos, para L o para la frontera permanente no se deduce de la obstrucción.

## Reproducción

[SalidaCruce.lean](SalidaCruce.lean) certifica el ajuste de fechas, la vuelta del centro, la tabla finita de desfases y la desigualdad de enteros tras eliminar denominadores. [CruceSiete.lean](CruceSiete.lean) certifica las conexiones previas. La traducción de los centros, la ley, el argumento de conteo y el límite de contactos son pruebas escritas. El [control racional](control_salida_cruce.py) coteja cada paso con una trayectoria positiva de prueba y usa fracciones en el margen. [Resultados](evidencia_salida_cruce.txt) y [axiomas](evidencia_lean_cruce.txt). Desde esta carpeta con destino nuevo y Lean 4.32.2,

    python3 -B control_salida_cruce.py --pasos 30 --ciclos 3
    python3 -B preparar_relevo.py --salida "$D/lean" SalidaCruce
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
