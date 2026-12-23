import CodexBTreintaYSeisDibujos

/- Codex B · R187. Mínimo para el formato de lectura pedido.
   Una letra revela el tipo de sitio y dos letras consecutivas
   revelan los dos relojes de la transición. Incluso si el código
   mira el entero completo, cuatro letras no alcanzan. -/
namespace CodexBCincoEsElMinimo
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra lee tipo de_sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBRetornoDeLetras (pareja)
open CodexBTreintaYSeisDibujos
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {α : Type} {c : ℕ → α} {t : α → ℕ} {x y : ℕ}
set_option maxHeartbeats 2100000

structure LeeBien (c : ℕ → α) (t : α → ℕ) : Prop where
  sitio : ∀ z, Sitio z → t (c z)=z%9
  tramo : ∀ x y, Sitio x → Sitio y → c x=c y → c (U x)=c (U y) →
    largo x=largo y ∧ impares x = impares y

theorem alcanza : LeeBien lee tipo := by
  refine ⟨fun _=>de_sitio,fun x y p q a b=>?_⟩
  have h := pareja p q (congrArg _ a) (congrArg _ b)
  rw [largo,largo,impares,impares,h]
  exact ⟨rfl,rfl⟩

theorem obtiene (h : LeeBien c t) (p : Sitio x) (q : Sitio y)
    (a : c x=c y) (b : c (U x)=c (U y)) : lee x=lee y := by
  obtain ⟨v,g⟩ := h.tramo _ _ p q a b
  exact letra p q (by rw [←h.sitio _ p,←h.sitio _ q,a]) (by
    rw [←h.sitio _ (CodexBRetornoDeLetras.sitio p),←h.sitio _ (CodexBRetornoDeLetras.sitio q),b]) v g

theorem separa (h : LeeBien c t) {a b : Fin 36}
    (p : Sitio x) (q : Sitio y) (r : CodexBAlfabetoCompleto.Lee (plan a) 4 x)
    (s : CodexBAlfabetoCompleto.Lee (plan b) 4 y)
    (e : ∀ i≤4, c (U^[i] x)=c (U^[i] y)) : a=b := by
  have z (i : ℕ) (u : i<4) : plan a i=plan b i := by
    rw [←r _ u.le,←s _ u.le]
    apply obtiene h (mantiene p _) (mantiene q _) (e _ u.le)
    simpa only [Function.iterate_succ_apply'] using e (i+1) u
  exact distintos a b (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))

theorem producto (a b : ℕ) (r : 36≤a*(b*(a*(b*a)))) : 5≤a+b := by
  by_contra! l
  have k : ∀ i j : Fin 5, i.val+j.val<5 →
      i.val*(j.val*(i.val*(j.val*i.val)))<36 := by decide +kernel
  exact r.not_gt (k ⟨a,by omega⟩ ⟨b,by omega⟩ l)

theorem minimo [Fintype α] (h : LeeBien c t) : 5≤Fintype.card α := by
  classical
  choose x p r using construye
  let s (u : α) := t u=2
  let A := {u // s u}
  let B := {u // ¬s u}
  let d (a : Fin 36) (i : ℕ) := c (U^[i] (x a))
  have b (a : Fin 36) (i : ℕ) (l : i≤4) :
      t (d a i) = if i%2=0 then 2 else 8 :=
    (h.sitio _ (mantiene (p a) i)).trans (alterna (p a) a (r a) i l)
  let g : Fin 36 → A × B × A × B × A := fun a=>
    (⟨d a 0,b a 0 (by decide)⟩,⟨d a 1,by unfold s;rw [b a 1 (by decide)];decide⟩,
     ⟨d a 2,b a 2 (by decide)⟩,⟨d a 3,by unfold s;rw [b a 3 (by decide)];decide⟩,
     ⟨d a 4,b a 4 (by decide)⟩)
  have j : Function.Injective g := by
    intro a a' e
    apply separa h (p a) (p a') (r a) (r a')
    intro i l
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact congrArg (fun y=>y.1.val) e
    · exact congrArg (fun y=>y.2.1.val) e
    · exact congrArg (fun y=>y.2.2.1.val) e
    · exact congrArg (fun y=>y.2.2.2.1.val) e
    exact congrArg (fun y=>y.2.2.2.2.val) e
  have u := Fintype.card_le_of_injective g j
  simp only [Fintype.card_fin,Fintype.card_prod] at u
  have v : Fintype.card A+Fintype.card B=Fintype.card α := by
    rw [←Fintype.card_sum];exact Fintype.card_congr (Equiv.sumCompl s)
  rw [←v]
  exact producto _ _ u

theorem cantidad : Fintype.card Letra=5 := by decide +kernel

end CodexBCincoEsElMinimo
#print axioms CodexBCincoEsElMinimo.alcanza
#print axioms CodexBCincoEsElMinimo.obtiene
#print axioms CodexBCincoEsElMinimo.separa
#print axioms CodexBCincoEsElMinimo.producto
#print axioms CodexBCincoEsElMinimo.minimo
#print axioms CodexBCincoEsElMinimo.cantidad
