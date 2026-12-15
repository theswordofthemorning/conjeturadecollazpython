# Ratón y Leonas · La copa de los radios mínimos

15 de diciembre de 2026 · [Radios](RADIOS_MINIMOS.md) · [Cotas](DOS_POR_CIFRA.md) · [Base anterior](DESPLAZADOS.md) · [Evidencia](evidencia_copa_radios.txt)

**Los 1918 padres que faltaban ganan progresiones nuevas.** Al conservar sólo el visitante elegido en cada uno y exigir que no esté disponible ningún nivel anterior a la salida, el último padre gana al paso 36 desde el corte 16. La unión con las reducciones anteriores pasa del 35,82711 % al 36,59999 % de la población pendiente. Las ganancias de los dos ensayos de distancias alcanzan entre ambos los 6800 padres, en cada uno parcialmente.

Se usa T en positivos, x/2 en pares y (3x+1)/2 en impares, continuando tras 1. Los relojes empiezan en cero. La masa es densidad natural relativa en los 6800 restos módulo 589824, equiponderados. Una reducción a un menor permite el paso de inducción si se cubren los demás casos. La llegada universal a 1 sigue abierta.

## Regla antes de contar

Sea n=r+589824t y X=T¹⁶(n). Para cada uno de los 1918 padres se conserva el [visitante más cercano en la cola](radios_minimos_20261215.jsonl), con signo y desempate fijos. Se toma t≥t₀. Se exigen tres condiciones.

1. El resto X módulo 8 queda fuera del corte binario 19. En estos padres no existen las [seis progresiones](VECINO_ANTERIOR.md) ni los desplazados iniciales de radio 128.
2. El valor s=v₂(X+1) es menor que el primer nivel k disponible en ese padre según [la tabla de ocho](SALIDA_OCHO.md). Así se descarta todo solape con esa regla. También se dejan de contar posibles ganancias donde habría niveles disponibles que finalmente fallan.
3. X y X+d coinciden tras L pasos y tienen igual peso en ese tramo. Como Tʲ(m+Bt)=X+d, la reunión da F en 16+L para la subclase iniciada en ese t, con visitante al paso j+L. Al aumentar t en 2ᴸ, ambos sitios del corte se trasladan por el mismo múltiplo de 2ᴸ.

Las dos primeras condiciones se leen en max(3,k) cifras de X. El exponente de tres en la pendiente hace que X recorra todos los restos módulo 2ᴸ. El umbral inicial sólo descarta un número finito de orígenes en cada padre.

## Cómo se cuentan las continuaciones

Al fijar un prefijo, ordenar los dos sitios por su pendiente en el parámetro que queda libre. Si el primero es a, el segundo tiene la forma 3ᵍa+D. El estado conserva g y D. La pendiente de a es impar. Por ello las dos paridades u posibles de a corresponden a dos mitades disjuntas de la clase. La paridad del segundo sitio es v=(u+D) módulo 2.

    h = g+v−u
    D′ = (3ᵛD+v−3ʰu)/2      si h≥0.

Si h=−1 se invierte el orden y se obtiene g′=1, D′=(1−3D)/2. A nivel cero se puede intercambiar la pareja para dejar D≥0. En el estado (0,0) todas las continuaciones cuentan. Al agotar el plazo sólo sirve ese estado.

Con l pasos restantes una reunión necesita g≤l. Si los dos pesos futuros son w y w−g, restar las fórmulas de [la corrección](DOS_POR_CIFRA.md#cuánto-obliga-la-distancia) da D=3ᵍA₁−A₂, con Aᵢ la corrección normalizada B/3 elevado al peso correspondiente. Luego −2ˡ≤6D≤3ᵍ2ˡ. Si g≥1 se puede usar w≥g y la monotonía del máximo para obtener D≤(3ᵍ−2ᵍ)·2^(l−g). El segundo control prescinde de este último recorte y procesa dos cifras físicas por vez.

## Qué cambia con el plazo

| L | Padres que ganan | Nuevas clases de parámetro módulo 2ᴸ | Ganancia en puntos porcentuales | Unión en % |
|---:|---:|---:|---:|---:|
| 16 | 1364 | 125408 | 0,02814 | 35,85525 |
| 21 | 1762 | 16969027 | 0,11899 | 35,94610 |
| 30 | 1913 | 33685039679 | 0,46135 | 36,28845 |
| 35 | 1917 | 1678528131136 | 0,71841 | 36,54551 |
| 36 | 1918 | 3611643143150 | 0,77289 | 36,59999 |

La unión final es 85514500495703/233646220902400. Con las clases reducidas anteriormente por Ratón y Leonas, la fracción de los positivos con las reducciones contabilizadas es 20118066602760535/20266198323167232. La última fila se escogió tras localizar el primer plazo que da ganancia en todos los padres del ensayo. Las reuniones de igual peso se conservan al prolongarlas.

**El último padre es 458751.** Con d=8912025 y j=19 la cuenta pasa de 0 a 124. Un ejemplo es n=37358165681176575 y su menor 33207258383280127. Se encuentran en 7028410798106 en los pasos 52 y 55. La minimalidad de 36 se refiere a este filtro, estas distancias y estos relojes alineados después de la visita. Cambiar de visitante puede cambiar también ese mínimo.

## Reproducción y alcance formal

[Por padre](copa_radios_20261215.jsonl) se guardan r, las cinco cuentas en el orden de la tabla y un testigo con t, n, menor y sitio común. [Los agregados](cruce_radios_20261215.jsonl) se expresan en unidades de 1/(6800·2⁴¹) para usar el denominador de la base anterior.

    python3 -B control_copa_radios.py --salida . --plazos 16 21 30 35 36
    python3 -B verificar_copa_radios.py --salida .
    python3 -B certificar_copa_radios.py --ruta . --destino "$directorio/CopaRadios.lean"
    lean "$directorio/CopaRadios.lean"

Los dos primeros usan Python con NumPy y los datos de [los mínimos](RADIOS_MINIMOS.md). El [recorrido por estados](control_copa_radios.py) y el [control por el origen](verificar_copa_radios.py) concuerdan en las 9590 cuentas. Para los dos últimos se usa un directorio temporal y LEAN_PATH con [VisitanteDesplazado](VisitanteDesplazado.lean) y sus dependencias. El [generador](certificar_copa_radios.py) produce la tabla de 1918 testigos. Lean 4.32.2 verifica en el núcleo los restos, el orden, las alturas y el coste para deducir `Directa n 52` en cada fila, con propext y Quot.sound. La selección, los mínimos, el descuento y las masas son comprobaciones enteras independientes de esa prueba.
