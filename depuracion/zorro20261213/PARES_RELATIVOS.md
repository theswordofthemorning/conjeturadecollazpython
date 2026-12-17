# Ratón, Leonas, Cigarras y Vicuñas · Contar pares sin esperar a uno

16 de diciembre de 2026 · C115, B106 y A105 · [Grafo](GRAFO_TERMINALES.md) · [Formalización](ParesRelativos.lean) · [Evidencia](evidencia_sincronia.txt)

## Una comparación entre dos prefijos

En los enteros positivos usar T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar, incluso después de 1. Escribir P(x,i) para el número de entradas pares entre x y Tⁱ⁻¹(x), con P(x,0)=0. Decimos que x lleva a y una ventaja de al menos d cuando existen i,j≥0 tales que

    Tⁱ(x)=Tʲ(y),     P(x,i) ≥ P(y,j)+d.

Se comparan dos prefijos concretos. No se exige que la diferencia sea única. Para componer un encuentro de x,y a tiempos i,j y otro de y,z a tiempos u,v se prolongan el primero u pasos y el segundo j pasos. El tramo común en y termina en j+u. Por aditividad de P las dos diferencias se suman. Una ventaja estrictamente positiva de x sobre sí mismo exige dos fechas distintas con el mismo valor, pues en una sola fecha P es único.

## Las cuatro bajadas

Cada paso de una [ruta decreciente](HUELLAS_PREFIJO.md) da ventaja no negativa. Las letras P y D son uno y dos pasos de T con una entrada par. R retrocede un paso impar. Para V de a=2b+1 a b tenemos F(b)≡3 módulo 4, con F(b)=3ʳu cuando b+1=2ʳu y u es impar. Mientras b es impar, T(a)=2T(b)+1 y F(b) se conserva al avanzar b. Tras la racha impar, b≡2 módulo 4 y

    T³(2b+1) = T²(b) = (3b+2)/4.

En esos tramos hay dos entradas pares frente a una. Esto prueba el resultado de V sin prolongar hasta 1. El cálculo da diferencias 1,1,0,1 respectivamente para los encuentros construidos. Lean sólo necesita y certifica la desigualdad débil de cada bajada.

## Cada flecha gana al menos un par

Sea S(a) el conjunto de terminales de todas las rutas de bajadas desde a, incluida la vacía. Sea sₙ el terminal único de 16n+11. Desde sₙ, la [racha impar](TRASLADO_BAJADAS.md) alcanza cₙ=24n+17, luego 2wₙ y wₙ, con wₙ=18n+13. Se consume una entrada par. Componiendo con cualquier ruta desde wₙ se obtiene ventaja al menos uno de sₙ sobre cualquier t de S(wₙ). La conclusión cubre todas las elecciones de hoja.

[El contraste en enteros](control_pares_relativos.py) revisa todos los caminos para 1≤x≤65 536 y las flechas desde los terminales de ese intervalo. Se llega a 1 en esa muestra. Hasta la primera llegada se contrasta la igualdad de los pesos cuando el extremo es distinto de 1 y la desigualdad general en los demás casos. R de 2 a 1 ilustra la diferencia entre detener el reloj y continuarlo.

El paso siguiente es [seguir una cadena con elecciones variables](ALTERNATIVA_TERMINAL.md).
