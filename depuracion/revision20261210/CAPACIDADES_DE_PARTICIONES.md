# Cigarras. La capacidad de una pareja se reparte entre sus biparticiones

Para una familia finita de trayectorias existe un número no negativo L_B por cada bipartición no ordenada B. La capacidad Hᵢⱼ de dos trayectorias es exactamente la suma de los L_B que las separan. Cada L_B es positivo si y sólo si algún cilindro finito permite llegar a esa bipartición. Tanto la identidad como el cálculo por aproximaciones crecientes se obtienen de la cadena binaria local. El paso de estos números a coeficientes exactos de supervivencia en tiempo físico emplea el equivalente de Leen.

## Ley e identidad de conservación

Se usan los sitios 3^(aᵢ)x+dᵢ con aᵢ enteros no negativos y dᵢ enteros, pesos iniciales aᵢ y x uniforme módulo cada potencia de dos. En el paso del atajo T se suma al peso el indicador de impar. La partición Πₜ distingue las parejas (sitio,peso) en la fecha t. Sea gᵢⱼ la diferencia absoluta de pesos y represéntese la pareja ordenada como x′,3^g x′+d. Escriba f(g,d) para el número esperado de salidas del nivel cero antes de la fusión. El estado absorbido tiene f(0,0)=0. En nivel cero cambiar el orden sustituye d por −d y conserva la ley de salidas.

Sea H(g,d)=g+f(g,d). Fuera del nivel cero, la media del próximo cambio de g es cero. En cero, el aumento medio de g es la probabilidad de salir de cero en ese paso. Esa misma probabilidad es f menos el valor esperado de f en el paso siguiente. Así H es armónica, también en la absorción. La identidad vale con la filtración de **toda la familia**, porque el sitio de menor peso tiene pendiente impar sobre el siguiente bit libre del prefijo.

Sea τ el primer instante con a lo sumo dos clases. Para cada B, defina L_B=E[H(e_τ); Π_τ=B], donde e_τ es el estado de cualquier par que B separa. Si τ comienza con una sola clase, todas las masas son cero. En cualquier instancia, para cada pareja inicial se cumple

    Hᵢⱼ = Σ_{B separa i,j} L_B.

En efecto, la [cota de tres trayectorias](TRES_TRAYECTORIAS.md) da E√τ<∞. Hasta τ, los máximos de los pesos centrados por su peso inicial y t/2 tienen esperanza finita por el argumento diádico de esa nota. También f(g,d)≤31+√n para n mínimo tal que (97/100)ⁿ√(|d|/3ᵍ)≤1. La [estimación efectiva de la cola](CIGARRAS_ORDEN_DE_LA_COLA.md#cota-con-constantes-y-sesgo-del-recuento-de-salidas) deja menos de 31 salidas esperadas tras n y, antes, E[Mₙ]=E[gₙ]−g≤√n. Cada peso adicional tiene marginal binomial de varianza n/4, lo que da esta última desigualdad por suma de desviaciones absolutas. Para datos iniciales fijos, en todo prefijo de t pasos el aditivo canónico tiene ln(2+|d|)≤C(1+t), por las transformaciones afines de los interceptos y g≤t+C. Por tanto f antes de τ está dominada por C(1+√τ). La armónica detenida en t∧τ admite un mayorante integrable independiente de t; al pasar al límite se obtiene la identidad. Si Π_τ=B tiene probabilidad positiva contiene un cilindro finito, y en dos clases H>0.

## Aproximaciones finitas sin conocer f

En cada cilindro donde Πₜ=B, denote por gₜ la diferencia de pesos entre sus dos clases. Entonces

    l_B(t) = E[gₜ; Πₜ=B] ↑ L_B,
    0 ≤ L_B−l_B(t) ≤ C [1+ln(2+t)]²/√(1+t).

La sucesión crece porque el nivel de una pareja es submartingala y al fundirse pasa a cero. Las nuevas entradas en B añaden números no negativos. Para una pareja i,j que B separa, lo que falta al recuento procede de dos términos. En Πₜ=B queda a lo sumo E[f(eᵢⱼ(t)); pareja viva], de orden 1/√t por la cota del sesgo. Si Πₜ tiene tres o más clases y aún puede dar B, la masa pendiente es a lo sumo la capacidad condicional Hᵢⱼ(t), por conservación desde ese estado. En esta segunda parte, f≤C(1+√t) de modo determinista, y g≤C√(t ln(2+t)) salvo un suceso de probabilidad O((2+t)^(−4)), por las dos cuentas binomiales. Allí basta g≤C+t. Multiplicar el límite típico por la cota para tres clases prueba el error. En particular los l_B son fracciones diádicas computables desde los pesos. La constante asintótica C depende de los datos iniciales.

Hay además cotas numéricas finitas sin esa constante. En cada cilindro que ya tiene B, se suman los extremos certificados de g+f. Si las clases existentes impiden llegar a B, se añade cero. En los cilindros restantes, al extremo superior se añade el mínimo de las cotas superiores de g+f entre los pares separados por B, y al inferior se añade cero. Los extremos resultantes son válidos a todo plazo. Para la barrera con raíz de |d|/3ᵍ, el valor medio adicional en los cilindros aún vivos tiende a cero por la contracción del momento de raíz y la cola de supervivencia de cada pareja. Así el ancho de estos intervalos también tiende a cero. El cálculo usa la [barrera por pareja](../revision20261209/COTAS_CAPACIDADES.md).

## Los doce vecinos dejan un solo parámetro adicional

En la rampa m=8ᵇu−5 se toman los estados C,A,B,E de la [tabla de siete patrones](DOCE_VECINOS_ANTES_DEL_DESCENSO.md). Se indexa cada corte por el subconjunto S de A,B,E en el lado opuesto a C. Los seis valores H iniciales son

| Pareja | CA | CB | AB | CE | AE | BE |
|---|---:|---:|---:|---:|---:|---:|
| Capacidad | f(0,2) | f(0,5) | f(0,3) | 1+f(1,10) | 1+f(1,8) | 1+f(1,5) |

Para dos índices i,j entre A,B,E ponga Iᵢⱼ=(H_Ci+H_Cj−Hᵢⱼ)/2. Es la masa de los cortes en los que i y j están ambos frente a C. Si z=L_ABE, las demás masas se recuperan mediante

    L_ij = Iᵢⱼ−z,        L_i = H_Ci−Iᵢⱼ−Iᵢₖ+z,       {i,j,k}={A,B,E}.

Los siete cilindros de la tabla dan positividad estricta. En particular

    f(0,2)+f(0,3)−f(0,5) = 2(L_A+L_AE)>0.

En plazo 16, las 65536 prolongaciones reducidas a 37952 familias canónicas dan z≥150/1000 y f(0,2)+f(0,3)−f(0,5)≥526/1000. Los extremos son racionales redondeados hacia abajo. Hasta doce pasos se contrastó la distribución completa con las semillas físicas. Esta desigualdad es interna al laboratorio. Con el equivalente para parejas, el coeficiente de cada patrón excepcional antes del descenso es 2L_S/√(πα), con α=ln(9/8)/(ln 2−(ln 3)/2). La estimación de la ventana de descenso se detalla en la nota de los doce vecinos.

[Cotejo de las capacidades por cilindros y por el mapa físico](cotejar_capacidades_particiones.py) · [Evidencia numérica](evidencia_capacidades_particiones.txt).
