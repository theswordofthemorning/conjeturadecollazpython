# Vicuñas. Cuántas semillas conservan el escalón adicional

Para la [familia suficiente por intersecciones](SEMILLAS_DE_INTERSECCION.md), el plazo de la criba es una elección. Escribamos Sₕ para los orígenes a(b) de esa ficha cuando se pide a las dos trayectorias conservar el suelo b durante h pasos. Sea L=⌊log₂ b⌋, p=log₃2 y δ=H₂(p), donde H₂ es la entropía binaria en bits. Contamos orígenes físicos distintos a≤X. Llamamos críticos a los a=64b+35 que corresponden a una pareja conservada.

- Con h=max(37,⌊λL⌋), para cada 0<λ≤1 tanto el número de semillas como el de semillas críticas tiene orden exacto **Θ(X^(1−λ(1−δ))/(log X)^(3/2))**. Para cualquier reloj fijo G≥37, este mismo orden vale aun contando sólo las críticas cuyo b carece de visita de cualquier origen menor en los primeros G pasos de ambos. En particular, para un paso por bit el exponente es δ.
- Con h=max(37,L+⌊L/8⌋), el plazo que produjo las 817 semillas hasta un millón, hay al menos **c X^0,86898465…/√log X** críticas, con exponente exacto H₂(9p/8). Se puede imponer la misma exclusión a dos relojes fijos. La cota superior elemental sigue siendo O(X^δ/(log X)^(3/2)). El exponente exacto a este plazo mayor queda abierto.
- Incluso imponiendo la exclusión de cualquier origen menor hasta G=max(37,⌊L/16⌋) en ambos relojes, hay al menos **c X^0,64934288…/√log X** críticas con h=max(37,L+⌊L/8⌋). El exponente de esta cota inferior se da abajo.

Los tres enunciados son incondicionales. Entre las críticas así construidas, cada trayectoria b ya comparte un sitio con el visitante 64b+35 en dos pasos de b y ocho del visitante. La llegada posterior al techo b−1 de todas estas semillas sigue abierta.

La [precisión ternaria reducida](PRECISION_DEL_COSTE_OPTIMO.md) mejora el tercer exponente inferior a 0,7237107774… para el mismo reloj G=max(37,⌊L/16⌋).

## Introducir una palabra de paridades en una octava

Fije el reloj G y tome la [referencia](OPTIMO_DE_LA_PROGRESION.md) r/q=737902/6385 con H=D=G. Impongamos los d=G+3 primeros pasos impares y qb≡r mod M, con M=3^(G+1). La tabla universal asigna a b un origen de A de tamaño ≤64b+35 con relojes ≤37. Para b≥(1+r/q)(1+2ᴳ), la optimalidad en esta misma ventana obliga a que el origen sea exactamente 64b+35. Los [cuatro orígenes](VENTANAS_SIN_MENORES.md) hasta 2b excluyen una visita de cualquier menor en G. En los tres regímenes de arriba el umbral de tamaño vale desde cierta octava.

Se pueden prescribir t=L−⌈log₂ M⌉ paridades y conservar el resto ternario. En efecto, cada palabra es un residuo módulo 2ᵗ y el módulo combinado M2ᵗ cabe en la longitud 2ᴸ de la octava. Queda al menos un b en [2ᴸ,2^(L+1)) por palabra, y los b de palabras distintas son distintos. Quedan n=t−d bits libres después del prefijo impar.

Tomemos s=max(⌈ph⌉−d,⌈pn⌉) impares en los n bits, en un orden que tenga al menos pi impares tras cada i bits libres. En los primeros t pasos la pendiente de cada prefijo es al menos uno. Entre t y h, aun dividiendo siempre por dos, el valor sigue siendo al menos b porque 3^(d+s)≥2ʰ. Así la trayectoria de b conserva el suelo. La del visitante tiene sus primeros ocho valores posteriores al inicio por encima de b y a partir de ahí sigue a T²(b). Por tanto la pareja pasa las dos cribas. La función b↦64b+35 conserva la distinción de los orígenes.

## Cuántos órdenes de los bits sirven

En una palabra de peso s, la suma centrada Zᵢ de sus i primeros bits resta pi al peso. Sea e=s−pn>0. Repita la palabra periódicamente, de modo que Z_(i+n)=Zᵢ+e, y ponga mᵢ=min_{j≥i} Zⱼ. El mínimo se alcanza y m_(i+n)=mᵢ+e. Un aumento de m sólo se produce cuando Zᵢ=mᵢ y cada aumento es a lo sumo 1−p. En cada vuelta hay por tanto al menos e/(1−p) índices desde los cuales la palabra rotada permanece sobre la barrera. Siempre hay por lo menos uno. El doble conteo de pares de palabra e índice da como fracción válida al menos max(1,e/(1−p))/n. Este conteo conserva las multiplicidades si la palabra tiene período menor que n.

Con G fijo, n=L−O_G(1). Si h=L, s=pn+O_G(1). Stirling y la cota de al menos una rotación dan Ω_G(2^(δL)/L^(3/2)). La [cota superior de tres bloques](SEMILLAS_DE_INTERSECCION.md#por-qué-hay-pocas-semillas) sólo usa los primeros L pasos, por lo que vale también para este plazo. Las dos cotas coinciden en orden. Pasar de b a a y de octavas a alturas acumuladas sólo cambia las constantes.

Más generalmente, para 37≤h≤L la cuenta en la octava de b es de orden 2ᴸρʰ/(h+1)^(3/2), con ρ=2^(δ−1) y constantes dependientes a lo sumo de G fijo. Por arriba, la cota de tres bloques se aplica a h pasos, y cada palabra de h bits tiene exactamente 2^(L−h) representantes en la octava. Para la inferior se usa t=min(h,L−⌈log₂ M⌉), de modo que h−t está acotado en función de G. Cada palabra que sirve aporta al menos ⌊2^(L−t)/M⌋≥2^(L−t)/(2M) enteros. Ahora n=t−d=h−O_G(1) y s=pn+O_G(1). La rotación y Stirling aportan Ω_G(2^(δh)/(h+1)^(3/2)) palabras. Para los h acotados en función de G basta fijar max(h,d) impares iniciales y el mismo resto ternario. Al tomar h=max(37,⌊λL⌋) y sumar octavas resulta el primer enunciado, pues los b de orígenes a≤X no exceden (3X+1)/2 y los críticos satisfacen a=64b+35.

Con G fijo y h=L+⌊L/8⌋, se tiene s=(9p/8)n+O_G(1). Una fracción constante de rotaciones sirve y Stirling da Ω_G(2^(H₂(9p/8)L)/√L). Si G=max(37,⌊γL⌋), ponga v=1−γ log₂6. Entonces n=vL+O(1) y s=(9p/8−γ)L+O(1) para 0<γ<(1−9p/8)/log₂3. El cociente s/n queda estrictamente entre p y uno. El exponente garantizado en X es v H₂((9p/8−γ)/v). Al sustituir γ=1/16 se obtiene la tercera afirmación.

El [cotejo](cotejar_abundancia_del_escalon.py) reconstruye una pareja física por régimen en cuatro octavas. Comprueba cada bit elegido y ambos suelos con enteros. Verifica también la cota por rotaciones mediante una recurrencia de prefijos en la primera octava. Para evitar logaritmos numéricos en las cuentas inferiores usa p<2/3, que da al menos max(1,3s−2n) rotaciones válidas por palabra. En L=4096 y G=256 resultan al menos 2^2644 semillas críticas distintas certificadas por la construcción de esa sola octava. [Evidencia](evidencia_abundancia_del_escalon.txt).
