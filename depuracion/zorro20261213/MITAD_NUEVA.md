# Ratón, Leonas, Cigarras y Vicuñas · Masa en la mitad recién admitida

16 de diciembre de 2026 · C104, B95 y A94 · [Masa anterior](MASA_PERSISTENTE.md) · [Último cuarto](ENTRADA_NUEVA.md) · [Evidencia](evidencia_transicion.txt)

## Una franja por altura

En positivos, T divide al par por dos y manda al impar a (3x+1)/2 incluso tras pasar por 1. La [red](RED_HUELLAS.md) usa los lados xₗ=9l+2 e yₗ=81l+20 para l<L, las fechas 0…H y todas las bajadas. Sea z≡2 módulo 9. Para d entero positivo tomar L=2¹⁹d y N=27d. Si 4z≤N, contar

    U(z,L,H) = #{L/2 ≤ l < L con xₗ conectado a z}.

Para cualquier H≥0 y cualquier [tabla](TABLAS_CONOS.md) válida de exponente s, mínimo m y máximo K se tiene

    U(z,L,H) > m/(5K) · (3N/(8z))ˢ.

Al pasar de una razón próxima a 64 a una razón 2 se paga una constante. El umbral empieza a alturas mayores. Para L=2^(h+1) basta h≥18 y 4z≤27·2^(h−18). El criterio se aplica por separado a cada altura admisible.

## Cómo llevar una rama al intervalo prescrito

Se conservan la raíz aperiódica y las ramas de [la inducción](MASA_PERSISTENTE.md#cómo-trasladar-las-desigualdades). Para cualquier extremo b≡2 módulo 3, 0<b≤N, tomar el primer k con 2ᵏb>27d. Se tiene k≥1 y 2ᵏb≤54d. Poner q=k+18, Y=2^q b. Los restos de las primeras 18 potencias de 2 recorren las unidades módulo 27. Elegir el único j entre 0 y 17 con 2ʲ≡Y−6 módulo 27 y definir

    x=(Y−2ʲ)/3,   l=(Y−2ʲ−6)/27.

Entonces x=xₗ. En el extremo bajo Y supera 27L/2 en al menos 2¹⁸, y se resta a lo sumo 2¹⁷. Arriba Y≤27L y se resta una cantidad positiva. De ahí L/2≤l<L. Para ver la trayectoria, escribir x=2ʲv con 3v+1=2^(q−j)b. La divisibilidad se sigue de la fórmula de x. Como q−j≥2 y b≥2, v>1 y v≡1 módulo 4. Tras j divisiones pares, D(v)=(3v+1)/4 y otras q−j−2 divisiones pares, se llega a b. Son q pasos de T y sólo bajadas de la red. Cada hoja de b ya está en x a fecha cero.

La visita a b evita duplicidades por disjunción entre ramas hermanas. [MasaCono](MasaCono.lean) ahora acepta cualquier predicado de índices izquierdos que cubra así el borde. Conserva las especializaciones anteriores. La rama desde b a z propaga la conexión con el mismo límite 16N<9L+2. [MitadNueva](MitadNueva.lean) certifica la colocación y [MasaMitad](MasaMitad.lean) la desigualdad entera con m sustituido por 1. Para s=3/5 se comprueban los pesos en Lean. Para s=91/100 se requieren las filas externas de nivel 20. La prueba escrita retiene m=2127 en ese nivel.

## Criterio y límite

Si fallara Collatz, un primer [elegido](INDUCCION_IMPARES.md) v que falla conservaría su mínimo en toda red que lo admite. Una cota superior U=o(L^0,91) a lo largo de una subsucesión ilimitada para cada uno de esos posibles mínimos fijos bastaría. La versión finita de [suficiente](MasaMitad.lean) permite un corte distinto por v. Como en [el argumento del margen](CONOS_UNIFORMES.md#5-aprovechar-el-margen), con los pesos estrictos basta incluso L^(0,91+o(1)).

La masa inferior rige también en la componente de 1. Los [terminales recién admitidos](ENTRADA_NUEVA.md) explican por qué contar muchos vecinos por sí solo no garantiza un encuentro con otro mínimo. El [control](control_mitad.py) recorre los 74 304 pares (d,b) admisibles para 1≤d≤128 y observa los 18 valores de j. La cota superior permanece abierta.
