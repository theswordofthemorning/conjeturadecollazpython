# Ratón, Leonas, Cigarras y Vicuñas · Una sola ventana para todas las bajadas

16 de diciembre de 2026 · C131, B122 y A121 · [TodasLasPrevias](TodasLasPrevias.lean) · [VentanaExacta](VentanaExacta.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Para el [mapa y el plazo λ](PLAZO_HOJAS.md), sea S(a) el conjunto de terminales por bajadas P, D, R, V desde a positivo. Sea sₙ el terminal de fuente n≥0 y Zₙ=27n+20. Una previa de n es 36n+26 o 108n+80, exactamente las preimágenes por T² de Zₙ. Entonces

    sₙ ∈ S(a)  ⇔  hay i en [0, λ(a)] con Tⁱa previa de n.

El [diccionario](DICCIONARIO_FUENTE.md) daba accesibilidad con plazo libre. Aquí no se concede siquiera un paso ordinario antes de abrir las ramas de S. La etiqueta 1 se trata [por separado](PREFIJO_EXACTO.md).

## Todas las apariciones cuentan

Para una bajada vertical de 2b+1 a b se cumple F(b)≡3 módulo 4. Ser previa de n en la fecha i+1 del padre equivale a serlo en la fecha i del hijo. Con b impar los valores iniciales 3b+2 y b son impares, y se itera la pareja hasta llegar a b≡2 módulo 4. Allí se comprueban las dos primeras posiciones por congruencias y luego T³(2b+1)=T²b. Esto vale para cada i, incluso en un ciclo.

## De las ramas a la ventana

En sₙ la previa aparece en su racha r=λ(sₙ). Se transmite hacia arriba siguiendo la ruta en sentido inverso. P suma uno, D suma dos y V suma uno. R resta uno porque su hijo b es impar y Tb es el padre, de modo que la previa en el hijo tenía fecha positiva. Las [desigualdades](RelojCorte.lean) de λ garantizan que el resultado cabe.

## De la ventana a una rama

Inducción fuerte en a. La previa en cero da la hoja por recuperación directa. En par se quita un paso, con D se quitan dos salvo la fecha uno que resuelve [la primera previa](PRIORIDAD_R.md). En vertical se usa la equivalencia anterior. Si sólo queda la racha, todas sus posiciones anteriores al extremo son impares. La única previa posible es la primera y vuelve a aplicar la prioridad R. Para a=1 no hay previa en su ventana. El argumento no descarta repeticiones ni convierte etiquetas en fechas únicas.
