# Vicuñas. Las dos familias triangulares con el mismo punto de partida

Para el atajo T, la raíz X es uniforme 2-ádica. En el instante cero seguimos las etiquetas (posición, contador impar) de X, 9X−1 y 9X+1, con contadores iniciales 0,2,2 respectivamente. Dos etiquetas coincidentes permanecen juntas. Sea t el número de pasos abreviados posteriores al arranque. En Cerdá corresponde a profundidad N=t+1. El acoplamiento usa el mismo X, sin presuponer que dos índices de fila concretos de triángulos distintos representen ese mismo X. A plazo fijo cada cuenta es una proporción exacta de clases de X módulo 2ᵗ.

## Qué pasa con los mismos alumnos

A t=6 el centro se junta sólo con el signo + en X≡15,23,55 (mod 64), y sólo con el signo − en X≡25. En ocho clases sólo se juntan los extremos y en 52 siguen separados los tres. Ninguna clase ha juntado a los tres. El primer ejemplo de coincidencia de los tres aparece en t=8. En t=16, las cinco cantidades, en el orden todos, sólo + con el centro, sólo − con el centro, sólo extremos y todos distintos, son 2276,5682,4211,14444,38923 sobre 65536.

Sean p₋,p₊ las probabilidades de que el centro siga separado del signo respectivo, p₂ la de que los extremos sigan separados y d la de tres etiquetas distintas. Los extremos tienen la ley del estado (0,2), pues 9X−1 es uniforme y el otro extremo le suma dos. Contar las cinco particiones posibles da exactamente

| Suceso al tiempo t | Probabilidad |
|---|---|
| Sólo + coincide con el centro | (p₂−d+p₋−p₊)/2 |
| Sólo − coincide con el centro | (p₂−d−p₋+p₊)/2 |
| Ninguno coincide con el centro | (p₋+p₊−p₂+d)/2 |
| Falta al menos una coincidencia con el centro | (p₋+p₊+p₂−d)/2 |

Así, dentro de las comparaciones discordantes, el signo + gana estrictamente más de la mitad a cada t≥5 por [la desigualdad para cada plazo](RELOJES_TRIANGULOS.md).

## La cola y los coeficientes

Partiendo de 16X−4,16X,16X+1, cuatro pasos dan 9X−1,X,9X+1 con los contadores requeridos. Antes de ese instante ninguna pareja se ha fusionado, pues sus etiquetas al cuarto paso todavía son distintas. El cilindro tiene probabilidad 1/16 en una raíz uniforme. El teorema de las tres traslaciones fijas de Leen sobre (x−4,x,x+1), condicionado a ese cilindro, da momentos finitos de orden p para cada 0<p<1 del primer encuentro equilibrado. Por tanto d(t)=o(t⁻ᵖ). [Leen, sección sobre ternas fijas](https://doi.org/10.5281/zenodo.23268753).

Para una pareja de estado (s,D), h=s+E[M], donde M cuenta las salidas desde contadores empatados. Ponga c=2/√π, h₂=h(0,2), S=h(2,−1)+h(2,+1)=4h(1,1) y Δ=h(2,−1)−h(2,+1). Bajo el teorema 7.2 de Leen, al multiplicar cada fila de la tabla por √t se obtienen respectivamente los límites c(h₂+Δ)/2, c(h₂−Δ)/2, c(S−h₂)/2 y c(S+h₂)/2. El signo + gana entre discordantes con probabilidad límite (1+Δ/h₂)/2. [Ley de parejas](https://doi.org/10.5281/zenodo.23268751) · [Identidad para S](COTAS_CAPACIDADES.md) · [Cota para Δ](BRECHA_TRIANGULOS.md).

Se certifica 19/50<h₂/S<2/5. En particular, **entre las raíces donde todavía falta al menos uno de los dos encuentros centrales, la fracción donde faltan ambos tiene límite estrictamente entre 3/7 y 31/69** (42,86 % a 44,93 % redondeados). Esta población excepcional cambia con el plazo. El cociente resulta de (S−h₂)/(S+h₂).

Para verificar cada extremo k=a/b se aplica la ecuación de recompensas g=r+Pg con masas enteras b·2²¹ en (0,2) y −4a·2²¹ en (1,1), más el término constante −4a·2²¹. Cada reparto de dos unidades envía una a cada hijo. El residuo final se acota con 3≤g≤28+[min(17s,167)+⌈√(4+|D|/3ˢ)⌉]/64 en estados vivos; la muerte vale cero. Para k=19/50 el límite inferior de h₂−kS es 340000949/1677721600; para k=2/5 el límite superior es −40864987/671088640. Se reconstruyeron estados y pagos con pasos físicos y aritmética entera independiente.

## Cota para que las tres sigan separadas

Se obtiene además d(t)=O(log(2+t)/t). Damos la deducción desde el lema de sectores estrictos y las estimaciones de parejas del mismo preprint de Leen. Primero se consideran tres traslaciones fijas y contadores iniciales iguales. Se detiene todo en la primera fusión σ. El tiempo es la suma del coste C de los pasos iniciados con empate de contadores y de las duraciones Rᵢ de J sectores con tres contadores distintos. Leen demuestra que E[C]<∞. Cada comienzo de sector consume una salida de alguna pareja. Los contadores de salidas de las tres parejas tienen colas exponenciales; una unión sobre ellas da P(J>m)≤A exp(−bm) para constantes positivas dependientes de la terna.

En la entrada θᵢ al sector i los dos huecos entre contadores ordenados son 1 y qᵢ. Para cada pareja su diferencia absoluta de contadores, detenida al fusionarse, menos sus salidas acumuladas es una martingala en la filtración común. En θᵢ∧n, usando θᵢ=∞ si falta el sector, la esperanza del nivel es a lo sumo la esperanza de las salidas totales. Fatou y la suma de las tres cotas dan E[qᵢ;θᵢ<∞]≤B uniformemente en i. Por el lema de sectores de Leen, condicionalmente a esa entrada, la probabilidad de durar más que u≥1 es a lo sumo min(Kqᵢ/u,K′/√u), ajustando el redondeo. Por tanto P(i≤J,Rᵢ>u)≤B′/u. Para i<j el suceso sobre la duración del sector i ya es conocido al entrar al j; se obtiene P(j≤J,Rᵢ>u,Rⱼ>u)≤B″/u^(3/2).

Tómese m=⌈a log(2+t)⌉ con a suficientemente grande. P(J>m)+P(C>t/2)=O(1/t). Si los primeros m sectores suman más de t/2, alguno supera t/4 o dos superan t/(4m): con un solo sector por encima de ese último umbral y máximo ≤t/4 la suma es menor que t/2. Por unión los costes son O(m/t) y O(m^(7/2)/t^(3/2)). Esto prueba la cota para la primera fusión de cada terna fija. Condicionar al cilindro de cuatro pasos cuesta a lo sumo un factor 16 y traslada el tiempo en cuatro unidades. La integrabilidad del tiempo de primera fusión no se deduce de esta cota.

## Verificación y alcance

[Conteo por prefijos e iteración literal](verificar_terna.py) hasta t=16, [cotejo entero de capacidades](cotejar_capacidad_terna.py) en perfil completo, [núcleos Lean](TernaVicunas.lean) para el cilindro y las identidades de partición. Las estimaciones probabilísticas y el paso al límite tienen prueba escrita. [Salida de los verificadores](evidencia_terna.txt). La comparación con el descenso de **cada candidato m** se estudia aparte en [el censo de tachadores](TACHADORES.md).
