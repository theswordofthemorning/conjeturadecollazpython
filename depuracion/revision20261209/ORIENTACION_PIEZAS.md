# Alpacas. Qué paridad abre una pieza de longitud impar

Trabajamos en la octava entera I_b=[2ᵇ,2^(b+1)), con piezas terminantes de carga q=E−2O recortadas en sus bordes. N_b(q) cuenta semillas. Sean U_b(q) y V_b(q) los números de piezas de **longitud impar** que comienzan respectivamente en un impar y en un par. Se cumple sin hipótesis

    U_b(q)−V_b(q) = N_b(q)−2N_{b−1}(q−1),    b≥1.

Una pieza par contiene tantos pares como impares. Una impar aporta un exceso de uno de la paridad de su comienzo. Los pares de la octava se corresponden, por división entre dos, con la carga q−1 en la octava anterior. La fórmula afina el [estimador por doblados](PIEZAS_DOBLADOS.md) conservando su signo. También se comprueba en clases vacías y en los dos bordes.

**Límite orientado.** Sea v=2/log₂(4/3), φᵥ la densidad normal centrada de varianza v y h la densidad de la cuenca. Fije t>0, H=⌊t√B⌋ y tome f∈C² de soporte compacto. Bajo la [ley gaussiana débil de carga](FRONTERA_CARGA.md), sin exigir tasa,

    (1/H) Σ_{b=B+1}^{B+H} (√b/2ᵇ) Σ_q f(q/√b)[U_b(q)−V_b(q)]
           → h∫ f(x)φᵥ′(x) dx.

Así, con un peso suave no negativo concentrado en cargas negativas predominan en este promedio las piezas impares que empiezan en impar. Para cargas positivas predominan las que empiezan en par. La afirmación es sobre el promedio de los conteos normalizados. No se presupone que toda pieza tenga una paridad preferida ni que ese signo se observe en cada octava.

**Prueba.** Ponga A_b(f)=Σ_q 2^(−b)N_b(q)f(q/√b). La identidad entera da el sumando como √b[A_b(f)−A_{b−1}(f)]−A_{b−1}(f′)+O_f(1/√b). En efecto, para x=q/√(b−1),
f((q+1)/√b)=f(x)+f′(x)/√b+O_f(1/b) uniformemente en q: en el compacto que cubre ambos soportes el cambio adicional de escala es O_f(1/b), y fuera de él todos los términos se anulan. La masa total de las medidas es ≤1. A_b(f)→h∫fφᵥ. En la suma por partes de los incrementos de A_b(f) se resta esa constante. Los dos bordes, divididos por H, son o(√B/H)=o(1), y las diferencias interiores de √b cuestan o(1) tras normalizar. El segundo término promedia hacia −h∫f′φᵥ=h∫fφᵥ′. Esto prueba el signo y el límite.

**Cuántas piezas tienen longitud impar.** Tomando |f|≤1 con soporte dentro de un intervalo abierto J y aproximando el signo de φᵥ′,

    liminf (1/H) Σ_{b=B+1}^{B+H} (√b/2ᵇ) Σ_{q/√b∈J}[U_b(q)+V_b(q)]
           ≥ h∫_J |φᵥ′(x)| dx.

Para J=ℝ la constante es h√(2/(πv)). En particular refuerza la cota inferior previa para el límite superior de las interrupciones por un factor dos: el número de piezas impares es a lo sumo el número total de cambios más uno. Si además se importa la tasa κ de Leen de vecinos sin fusión temprana, el número total de piezas es ≤(κ+o(1))2ᵇ/√b. En el muestreo que pondera cada pieza por √b/2ᵇ en esas H octavas, la fracción de longitud impar tiene límite inferior ≥h√(2/(πv))/κ. [Leen, sincronización](https://doi.org/10.5281/zenodo.23268751).

El [control entero](verificar_longitudes.py) verifica la identidad para todas las cargas de cada octava hasta el exponente seleccionado. En I₂₁ observó 750488 piezas impares de un total de 1058438. La [prueba por dos ramas](LONGITUDES_PIEZAS.md) controla la longitud media en cada ventana individual.
