# Vicuñas. Cuántas imágenes admiten una predecesora mucho menor

En el atajo positivo, una palabra con j pasos y s impares tiene pendiente directa P=3ˢ/2ʲ y es compatible con una clase de imágenes y módulo 3ˢ. A presupuesto fijo y para imágenes grandes, una pendiente P>K significa que la preimagen tiene una parte proporcional menor que y/K. Se pregunta por la **unión de congruencias** de todas las palabras con P>K, a cualquier profundidad, con K≥1. Se usa la medida uniforme en dígitos ternarios, o bien el límite de las fracciones de restos al aumentar la profundidad. En enteros ordinarios con un tope fijo, esas fracciones son densidades naturales.

**Cota.** La medida de la unión es a lo sumo 1/K². Por ejemplo, para K=9 como máximo el 1/81 de los restos ternarios admite ese factor. Para todo K≥1 la medida es al menos (1/3)·K^{−ln3/ln(3/2)}. Si se cuentan las palabras con multiplicidad en su primer cruce, la suma de sus medidas está entre 4/(9K²) y 1/K².

**Prueba.** Lea la palabra hacia atrás desde la imagen y deténgase la primera vez que P>K. Todo testigo de factor mayor que K contiene uno de estos prefijos. Las palabras de primer cruce son prefijos incompatibles como cadenas de bits, aunque sus clases de restos ternarios pueden solaparse. Asigne probabilidades auxiliares 1/4 al bit par y 3/4 al impar, independientemente. La probabilidad de la palabra es

    (1/4)^(j−s)(3/4)^s = 3ˢ/4ʲ = P²/3ˢ.

Los incrementos del logaritmo del producto tienen media (3/4)ln3−ln2>0. La ley fuerte de los grandes números da probabilidad uno de cruzar K. En el primer cruce, K<P≤3K/2. Sumando las probabilidades disjuntas se obtiene

    4/(9K²) ≤ suma_de_primeros_cruces 1/3ˢ ≤ 1/K².

La medida de la unión no supera la suma. Para una cota inferior de la propia unión basta la palabra de puros impares con s=⌊log(K)/log(3/2)⌋+1. Su clase y≡−1 mod 3ˢ tiene medida 3^(−s)≥(1/3)·K^{−ln3/ln(3/2)}. La prueba distingue la ley auxiliar en palabras de la ley ternaria de las imágenes; no requiere que dos órbitas enteras sean independientes.

El resultado complementa el [censo para K=1](LIMITES_PREDECESORAS.md) y la [prueba que permite buscar en cualquier punto del camino](ENCUENTROS_CON_MENORES.md). Al condicionar un punto de llegada a la trayectoria de un candidato, su resto puede estar sesgado. La cota por sí sola no permite multiplicar probabilidades de descartes de varios pasos, ni intercambiar en enteros ordinarios profundidad infinita y tamaño de la ventana.

[Comprobación racional a plazos finitos](cotejar_factores.py) · [Evidencia](evidencia_factores.txt).

Las [dos leyes de primer cruce](DOS_LEYES_PRIMER_CRUCE.md) precisan la constante al crecer K y la relación con las clases binarias de semillas.

**Antecedente.** El mayorante cuadrático por suma de primeros cruces ya figura en el §7 del trabajo 177 de Weaver y en el §3 de Lean Assurance Lab. [Antecedentes](AUDITORIA_EXTERNAS.md). El control de llegadas tardías del §5 permite aplicarlo en enteros para K=1 o 9, incluso sin plazo. [Fuente primaria](https://rstation.ai/problems/collatz/papers/229/v1) · [Aplicación local](VISITAS_SIN_TOPE.md).
