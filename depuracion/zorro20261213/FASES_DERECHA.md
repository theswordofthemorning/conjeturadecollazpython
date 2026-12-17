# Ratón, Leonas, Cigarras y Vicuñas · Las tres reuniones de la derecha

17 de diciembre de 2026 · C244, B235 y A234 · [Salida](SALIDA_CRUCE.md) · [Rectángulos](RECTANGULO_SIETE.md) · [Lean](FasesDerecha.lean) · [Control](evidencia_fases_derecha.txt)

Para T en positivos tomar la mitad del par y (3x+1)/2 en impares, incluso tras 1. Escribir x∼y si Tⁱ(x)=Tʲ(y) en fechas naturales independientes. Para t≥0 poner z=9t+8, uₜ=z−1, yₜ=9z−8 y P(t) si uₜ∼yₜ. Suponer z=2ˢv con s≥7, v impar, X=3ˢv−1 y **2³⁰∣X+2**.

**En el prefijo común de treinta bits de [C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17), la derecha sí permite cerrar tres consultas L.** Cuando s≥55 aparecen las tres. En cada una K conserva por separado los dos lados del par original. Esta sustitución por sí sola deja abierta la reunión entre los lados.

## C244 · Tres reuniones explícitas

Tomar una de las [rutas](CRUCE_SIETE.md#c241--tres-encuentros) con 0≤d≤s−7 y escribir

    a=s−d−1,   w=3ᵈv,   m=2^(a−6)w,   K=64m−1,   L=384m−2.

Para cada fase admisible a<s de la tabla, T^(a+1+i)(u_L)=T^(a+1+i)(y_L)=(X+2)/2ⁱ. El número X+2=3^(a+1)w+1 es el mismo en todas las rutas.

| a | i | Fecha desde ambos extremos de L | w mod 2ⁱ | Sitio con el resto mínimo |
|---:|---:|---:|---:|---:|
| 22 | 11 | 34 | 1693 | 77824414919 |
| 51 | 27 | 79 | 4051215 | 195020674659784415876372 |
| 54 | 29 | 84 | 150045 | 48755168664946103969093 |

**Prueba directa.** Basta para cada fila que 2ⁱ divida X+2. El resto de w es único porque 3^(a+1) es impar. Para el representante mínimo se comprueban los valores de la tabla y los pesos a−2 y a−4 de los dos caminos en la fecha indicada. Al sumar 2ⁱn a w, los dos orígenes aumentan respectivamente en 27·2^(a+1+i)n y 243·2^(a+1+i)n. La [traslación por paridades](../raton20261212/TresUnos.lean) aumenta ambos destinos en 3^(a+1)n. La tabla, los restos y la extensión están certificados en [FasesDerecha.lean](FasesDerecha.lean).

Entonces P(L) vale sin hipótesis de reunión adicional. Por los tres encuentros de C241,

    u_K ∼ uₜ,      y_K ∼ yₜ,      P(K) ⇔ P(t).

En efecto y_K∼y_L∼u_L∼yₜ. Llegar a demostrar P(K) usando sólo esta equivalencia y P(t) sería circular.

## B235 · Exhaustividad con relojes independientes

Supóngase además

    v > 200·2³⁰·(3/2)^(s+30).

En **cada** ruta no hay reunión directa en K con ambas fechas hasta a+30. En L con ambas fechas hasta a+31 las únicas reuniones son las tres filas admisibles de C244 y sus prolongaciones con las dos fechas iguales. Dentro de su ruta la fecha indicada es la primera.

### Las pendientes desiguales

En K los extremos son 9·2ᵃ·3ᵈv−2 y 81·2ᵃ·3ᵈv−17. En L son 27·2^(a+1)·3ᵈv−11 y 243·2^(a+1)·3ᵈv−98. En cualquier palabra de paridades, un paso par divide por dos pendiente e intercepto y uno impar multiplica por 3/2 y suma 1/2 al intercepto. Los coeficientes de v en el plazo tienen denominador divisor de 2³⁰. El valor absoluto de cada intercepto tras j pasos está acotado por 99·(3/2)ʲ, como se ve siguiendo su magnitud más uno. Una diferencia de pendientes no nula de al menos 2^(−30) no puede compensarse con los interceptos bajo la cota supuesta.

### Las pendientes iguales

Las pendientes iniciales de cada par difieren por un factor nueve. La valoración binaria fuerza fechas iguales si empatan. Hasta la fecha a de K los términos independientes son los negativos de las magnitudes 2,1,1,… y las de la vuelta de 17. Hasta la fecha a+1 de L se obtienen las listas

    11 → 16 → 8 → 4 → 2 → 1 → 1 → …
    98 → 49 → 73 → 109 → 163 → 244 → 122 → 61 → …

La segunda sigue desde 61 por la vuelta de 17. Las magnitudes nunca coinciden en esos tramos. Las palabras indicadas están fijadas por las potencias de dos en los términos variables.

A partir de la alineación, en las parejas (X,Zₐ) de K e (Y,Zₐ) de L se tiene, por [SalidaCruce.salida](SalidaCruce.lean),

    Y=(X−2)/3,   Zₐ=(X+1)/3^(eₐ−3)−gₐ,

donde gₐ es la magnitud después de a pasos desde −17 y eₐ cuenta sus entradas pares. Poner W=X+2. Los tres sitios son afines en W y tienen las formas iniciales

    W−2,    W/3−4/3,    3^(3−eₐ)W−(gₐ+3^(3−eₐ)).

Durante treinta pasos basta seguir el exponente de tres de la pendiente y la magnitud con signo c que se resta. Su denominador es impar. El término variable es par antes de cada paso por 2³⁰∣W. Si el numerador de c es par se sustituye c por c/2. Si es impar se usa (3c−1)/2 y se suma uno al exponente. La potencia de dos en el denominador de la pendiente es común a los tres. En Y se obtiene c=0 y exponente cero desde el tercer paso. Así Tⁱ(Y)=W/2ⁱ para 3≤i≤30. En particular Y∼X+2.

Para 6≤a≤98 se comprobaron las treinta transiciones y el origen. [FasesDerecha.lista](FasesDerecha.lean) calcula en el núcleo con denominador común 3^(eₐ+1). En X contra Zₐ no hay empates simultáneos de exponente y magnitud. En Y contra Zₐ sólo los de C244, con los primeros tiempos 11,27,29 desde la alineación. A partir de a=99 hay al menos 36 pares. El desfase inicial en L es eₐ−4≥32 y en K es eₐ−3≥33. Ninguno puede agotarse en treinta pasos. Esto cubre también las fases de una racha arbitrariamente larga.

## A234 · Qué queda en la franja

En los mismos ≥2^(0,912h) orígenes de [B233](SALIDA_CRUCE.md#b233--de-los-empates-de-pendiente-a-los-encuentros-físicos), s=⌈2h/125⌉ y v es de orden 2^(h−s). La condición de tamaño anterior se cumple para h grande pues h−s−s log₂(3/2) crece linealmente con coeficiente positivo. La elección de treinta bits es exactamente la de C242.

Para un D≥0 fijo usar [R_D](RECTANGULO_SIETE.md#b234--elegir-ocho-valoraciones-sin-circularidad). Todos los K están en R y

    K+1=2ᵃ·3ᵈv,   ν₂(K+1)=a,   ν₃(K+1)=d,

porque 3∤z y v es impar. Si d≥D+8 se omite K. Si d<D y s≥D+13 se tiene a≥13 y se omite también. Para s suficientemente grande quedan exactamente los ocho d entre D y D+7. Todos conservan la obstrucción de B233 a la reunión directa hasta H−d−1. Los tres K que permiten reemplazar íntegramente el par de origen tienen d=s−23, s−52, s−55 y quedan fuera de esa franja para s≥D+63.

Por ejemplo, con D=0 se guardan los ocho primeros K y con D=1 se desplaza la lista un lugar. Las preguntas L de las rutas también pertenecen a R_D porque L+1 es impar y L≡62 mod 64. En las ocho rutas retenidas, B235 descarta para h grande la reunión directa de L en los primeros a+31 pasos. Queda abierta la comparación de L hasta el plazo largo de B233 y el uso de consultas de otros orígenes. Contar ocho preguntas por origen no acota por sí mismo la frontera permanente.

## Evidencia y reproducción

La prueba en Lean cubre los tres encuentros generales de C244, su transporte, las 93 comparaciones de centros por cada lado y el término de la vuelta en 99. Las cotas de tamaño, la exhaustividad física y el paso asintótico son escritos. [Control racional e independiente por enteros](control_fases_derecha.py), [resultados](evidencia_fases_derecha.txt) y [axiomas](evidencia_lean_rectangulo.txt). Desde esta carpeta, con destino nuevo y Lean 4.32.2,

    python3 -B control_fases_derecha.py --rachas 7 22 23 51 52 54 55 99 128 256
    python3 -B preparar_relevo.py --salida "$D/lean" RectanguloSiete FasesDerecha
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
