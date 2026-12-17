# Ratón, Leonas, Cigarras y Vicuñas · Huecos y ciclos en la lista de visitas

16 de diciembre de 2026 · C125, B116 y A115 · [IntervaloVisitas](IntervaloVisitas.lean) · [Evidencia](evidencia_extremos.txt)

## Un hueco obliga a volver

En T positivo continuado tras 1 escribir x ⇝ t si alguna fecha de x permite bajar a t. Tomar C como la unión de todas las hojas de Tⁱ(x) con 0≤i≤H o como los terminales de la componente inicial de x en Red(L,H). En el segundo caso x debe ser un lado admitido.

Sean i<j dos fechas desde 2 en las que x visita, respectivamente, 27n+20 y 27m+20. Si sₘ está en C pero sₙ falta, **la órbita de x acaba en un ciclo distinto del de uno**. Por consiguiente, tanto para una órbita que llega a 1 como para una que diverge, C recoge un segmento inicial sin huecos de los terminales correspondientes a las visitas de x. Al hablar de una componente se considera sólo su intersección con esa lista. Puede contener otros terminales procedentes de otros lados.

## Prueba por el primer arco exterior

En realidad basta que x ⇝ t con t terminal ausente de C y que t ⇝ b para algún terminal b de C. La [representación por caminos](RETORNO_FUENTE.md) da un primer arco exterior desde sₗ∈C con sₗ accesible desde x y wₗ ⇝ t. No caben todas las hojas de wₗ en C.

Permitir ahora un arco desde una fuente sólo cuando todas las hojas de su rama D estén en C, y fijar un selector en cada destino. La [conservación entre hojas](HojasComunes.lean) identifica, dentro de la huella o de la componente, la propiedad de llegar por estos arcos a sₗ. La propiedad es invariante porque sₗ carece de arco permitido y los demás tienen a lo sumo uno. Como sₗ llega a sí mismo, b también llega a sₗ. Se obtiene wₗ ⇝ t ⇝ b ⇝ sₗ. Por el [diccionario](DICCIONARIO_FUENTE.md) Zₗ es periódico. La órbita original llega a Zₗ porque x ⇝ sₗ, y Zₗ≥20 excluye el ciclo de 1.

Aplicar lo anterior a t=sₙ y b=sₘ. El orden de las visitas da sₙ ⇝ sₘ. La formulación con cualquier t y b sirve también para [cerrar el intervalo por sus dos extremos](SELECTOR_FINAL.md).
