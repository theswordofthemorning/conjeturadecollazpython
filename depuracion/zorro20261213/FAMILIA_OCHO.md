# Ratón, Leonas, Cigarras y Vicuñas · Una familia de coste ocho

16 de diciembre de 2026 · C63, B54 y A53 · [El caso 88](ORIGENES_HUELLA.md) · [Terminales](TERMINALES_HUELLA.md) · [Evidencia](evidencia_terminales.txt)

## Resultado

Para enteros positivos se usa T(a)=a/2 en pares y (3a+1)/2 en impares, incluso después de 1. Un visitante de índice l≥0 puede partir de xₗ=9l+2 o de yₗ=81l+20. En ambos casos cuesta xₗ. Su [huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) permite hasta J pasos ordinarios, cero o más bajadas y una salida opcional. El coste mínimo de que la huella contenga un m prescrito es H(J,m).

**Para cada plazo entero J≥0 hay infinitos objetivos con H(J,m)=8m.** Con t entero no negativo basta tomar

    L = 14+⌈3J/2⌉,    e = J+4+L,    m = 88+4·3ᵉt.

El caso t=0 funciona simultáneamente para todos los plazos. Para t>0 el periodo suficiente depende de J. [FamiliaOcho.familia](FamiliaOcho.lean) da la igualdad en forma de un testigo y una cota universal, sin hipótesis sobre la conjetura. En la fase 3 el plazo propio depende del índice. Esta construcción con J fijo no identifica pendientes al plazo propio.

## Desplazar una cadena de bajadas

El objetivo m es par y vale 1 módulo 3. Ninguna de las dos salidas no triviales I y U puede producirlo. Invertimos primero la cadena de n bajadas, conservando en paralelo un valor b de la base y un desplazamiento d. Para b+1=2ʳv con v impar mantenemos 2ʳ⁺²∣d. Al empezar en 88 basta 4∣d. La condición preserva F(b) módulo 4, incluso después de dividir por la potencia de dos de b+1.

| Inversa | Valor de base nuevo c | Desplazamiento nuevo f | ν₂(c+1) |
|---|---|---|---|
| P | 2b | 2d | 0 |
| D | (4b−1)/3 | 4d/3 | 1 |
| R | (3b+1)/2 | 3d/2 | r−1 |
| V | 2b+1 | 2d | r+1 |

Cuando hay otra bajada que invertir se reserva un factor de 3 de d. Las congruencias de la trayectoria desplazada autorizan entonces la misma operación en la base. La condición binaria se conserva y d(c+1)≤f(b+1) en cada fila. [DesplazarHuella](DesplazarHuella.lean) encadena las desigualdades y registra el producto de factores 2, 4/3 y 3/2. Se admite que una bajada llegue a un múltiplo de 3.

## Proyección del origen

Sea d=m−88. Supongamos que la llegada desde a toma j pasos ordinarios de peso p, seguidos por n bajadas. **Si 4∣d y 3^(p+4+n)∣d, el coste es al menos 8m.** Tras la proyección de las bajadas se tiene

    Tʲ(a)=z+3ᵖw,   81∣w,   d(z+1)≤89·3ᵖw,

y z baja a 88. Al [proyectar el prefijo](RachaDerecha.lean) se obtiene a=b+2ʲw con Tʲ(b)=z y el mismo peso p. Por 3ᵖb≤2ʲz resulta bd≤89·2ʲw. La divisibilidad por 81 conserva el lado. El índice de b es por lo menos 78 por [OchoHuella.minimo](OchoHuella.lean).

Si el índice supera 78, en la izquierda b≥713>8·89 y en la derecha b≥6419>72·89. En cada lado el incremento 2ʲw es suficiente. El extremo derecho y₇₈=6338 evita el 88 en todas las bajadas de su órbita hasta 1 o 2. Para x₇₈=704 sólo cabe j≤3, pues desde T⁴(704)=44 ya se evita el 88. En este borde p=0, por lo que 2ʲw es el desplazamiento d multiplicado sólo por factores 2, 4/3 y 3/2. Ningún producto de ellos pertenece a [704/89,8). Basta comprobar siete factores, pues (4/3)⁸>8. [SaltoOcho](SaltoOcho.lean) verifica la separación con enteros, incluido d=0. [ProyeccionOcho.necesario](ProyeccionOcho.lean) concluye la cota.

## Longitud suficiente

Como m≡7 módulo 9, el origen 8m es izquierdo y llega por tres bajadas P sin gastar reloj. Si hubiera otro más barato, xₗ≤8m−9 y por tanto a+1≤72(m−1). La [cota del visitante](VentanasHuella.lean) fuerza

    4ⁿ·2ᴶ ≤ 3ⁿ·3ᴶ·72.

Sirve todo L≥0 con 4^(L+1)·2ᴶ>72·3^(L+1+J). Así n≤L, p≤J y basta el exponente e de la fórmula inicial. Para L=14+⌈3J/2⌉ se verifican J=0,1 y el paso de J a J+2 multiplicando los lados por 256 y 243 respectivamente. [FamiliaOcho](FamiliaOcho.lean) permite también escoger el menor L que supera esta comparación.

## Exponentes mínimos hasta 31

En esta sección e es el menor entero no negativo que conserva el coste 8m para **todo** t≥0 en m=88+4·3ᵉt. Cada fila es una comprobación finita sobre coeficientes afines válida para infinitos t. El cálculo es externo a Lean.

| J | 0 | 1 | 2 | 3–8 | 9–11 | 12–13 | 14–16 | 17–19 | 20–23 | 24–27 | 28 | 29–30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| e mínimo | 7 | 9 | 11 | 13 | 14 | 16 | 17 | 20 | 21 | 23 | 24 | 25 | 29 |

Para J=24 la fórmula suficiente da 78. En cambio basta 23. En e=22 el multiplicador 254734021 permite llegar desde y del índice 24257949311782291835 en 24 pasos y 26 bajadas. Al reducir e se multiplica t por la potencia de tres correspondiente. El mismo contraejemplo descarta todos los exponentes menores. Los [32 testigos](exponentes_ocho_20261216.jsonl) incluyen el lado, el índice y la ruta de bajadas en sentido directo.

**Comprobación superior.** Sea Δ=4·3ᵉ. El [primer programa](exponente_ocho.py) parte de 88+Δt, con t≥1. Se invierten las bajadas y luego T, registrando r+st. Si durante la inversión del prefijo quedan i pasos posibles, todo visitante más barato debe satisfacer

    2ⁱ(r+st+1) ≤ 3ⁱ(72(88+Δt)−78).

La misma desigualdad con i=J vale durante la inversión de las bajadas. Se descarta una rama si falla en t=1 y la pendiente izquierda es al menos la derecha. En cada fila de prefijo se resuelve la congruencia con 2 módulo 9 y 20 módulo 81 y la desigualdad estricta de coste en la progresión resultante. Si se acaban los factores de 3 y la pendiente izquierda es menor, la elección de i impares inversos y la congruencia final de y dan un testigo para t suficientemente grande. El programa exige la pendiente estricta en esa rama. Las filas aceptadas de la tabla conservan por lo menos un factor de tres en todo nodo activo.

**Segundo recorrido.** El [control por niveles](control_exponente_ocho.py) opera en 88 con la razón 2ᵇ/3ᵏ. En la inversión de bajadas comprueba 2^ν₂(r+1)∣2ᵇ. Verifica que k<e en cada estado activo. Si la congruencia del lado es compatible con los 3^(e−k) disponibles, exige coste suficiente tanto en t=1 como en la pendiente. También reproduce directamente todas las rutas de e−1. El [cruce](cruce_exponente_ocho_20261216.jsonl) conserva ambas restricciones que pueden agotar el exponente. Se cuenta cada estado activo (j,r,b,k) una vez, incluida la capa de bajadas con j=0.

La minimalidad se refiere a esta progresión y al objetivo prescrito. El 88 y sus desplazados son pares. Si aparecen como puntos intermedios de otra huella se puede seguir bajando para buscar un apoyo más barato. La [reproducción conjunta](FECHAS_TERMINALES.md#reproducción) distingue los cálculos de las garantías universales.
