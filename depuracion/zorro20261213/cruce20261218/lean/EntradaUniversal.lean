import MuchasAltas
import EtiquetasPeriodicas

/-!
  El mismo certificado sirve para dos problemas diferentes. Con
  reserva se exige la primera entrada a un umbral. Si el destino b
  no tiene antecesores por debajo de b/64, basta la visita sin reserva.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

def Datos :=
  ∃ v, Etiquetas v ∧ ∃ F, Deficit F 2400 8434 417321 111279984 ∧ ∀ y∈F, Offers y

def Piso (b : ℕ) := ∀ x : ℕ, 0<x → ∀ i : ℕ, collatz^[i] x=b → b≤64*x

theorem Datos.contar (datos : Datos) (ho : Odd b) (hb : b≤B) (hs : Salida b B R u)
    (hu : u≤2^K*B) (hp : θ → 429591≤R) (hx : ∀ x r e, r≤420000 →
      Banda u x r e (2^19000) → B≤64*x)
    (hn : 2^M*B≤N)
    (he : 399922 + (440229+K) = M) (hl : 266 + (440229+K) = L+16999) :
    ∃ A : Finset ℕ, (∀ n∈A, Meta θ B b N n) ∧ N ≤ 2^L*B*A.card := by
  obtain ⟨v,hv,F,hf,hg⟩ := datos
  obtain ⟨r,hr,e,S,hS,hs'⟩ := rutas hv hs.digito hf
  apply agrupar (separadas hs' hs.simple) hS
  intro x h
  obtain ⟨hv',ht⟩ := hs' x h
  exact en_hoja ho hb hs hv' hu hr hp (hx x r e hr hv') ht hg hn he hl

theorem Datos.umbral_largo (datos : Datos) (ho : Odd b) (hb : b≤B) (hu : ¬3 ∣ b)
    (hn : 2^1091459*B≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, N<3*n ∧ n<N ∧ Odd n ∧ Enters B b n) ∧
      N ≤ 2^674804*B*A.card := by
  obtain ⟨u,h⟩ := elegir ho hu hb 429591
  obtain ⟨A,ha,hA⟩ := datos.contar (θ:=True) (L:=674804) ho hb h
    (h.techo alto_max) (fun _ => le_rfl) (fun x _ _ hr ha =>
      elevar h ha (hr.trans (by decide))) hn (by decide) (by decide)
  refine ⟨A,?_,hA⟩
  intro n h'
  obtain ⟨hl,hr,hodd,⟨i,hi,hf,ht⟩,he⟩ := ha n h'
  exact ⟨hl,hr,hodd,⟨i,hi,hf trivial,ht⟩,he⟩

theorem hoja_alta (h : Salida b B 2100 u) (hb : Banda u x r e (2^19000))
    (hr : r≤414854) (hx : 2^10000*B<x) (hp : Protegido B x r)
    (ht : Trace x t 9591 436430) :
    ∃ k, Dispuesto True B b (1+(r+9591)) k t := by
  have hh : 2^9591*B<x :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))).trans_lt hx
  have hh' : B≤64*x := by
    have hB := Nat.le_mul_of_pos_left B (Nat.two_pow_pos 9591)
    clear * - hh hB
    omega
  obtain ⟨d,hd⟩ := h.paso
  have hc := hb.camino.trans ht
  have hu : Protegido B u 1 := by
    intro i hi
    exact h.guardia (by decide) (Trace.refl (show 0<u by have := h.digito;omega)) (by omega)
  exact ⟨_,hd.trans hc,aislado h.simple (trace_leads hc),precio_bajo ht hh',
    by omega,fun _ => hu.une hc (hp.une ht (cubierto ht hh))⟩

theorem Datos.interior (datos : Datos) (ho : Odd b) (hb : b≤B) (h : Salida b B 2100 u)
    (hn : 2^841393*B≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, Meta True B b N n) ∧ N ≤ 2^424738*B*A.card := by
  obtain ⟨v,hv,F,hf,hg⟩ := datos
  obtain ⟨r,hr,e,S,hS,hs,hp⟩ := protegidas hv h.digito (seguridad h) hf
  apply agrupar (separadas hs h.simple) hS
  intro x hx
  obtain ⟨hv',ht⟩ := hs x hx
  obtain ⟨hc,hl⟩ := hp x hx
  have hu := h.techo (K:=1229) (by decide +kernel)
  exact reune_hoja ho hb hv' hu (fun _ => hoja_alta h hv' hr hl hc) ht hg hn (by decide) (by decide)

theorem Datos.umbral (datos : Datos) (ho : Odd b) (hb : b≤B) (hu : ¬3 ∣ b)
    (hn : 2^841393*B≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, N<3*n ∧ n<N ∧ Odd n ∧ Enters B b n) ∧
      N ≤ 2^424738*B*A.card := by
  obtain ⟨u,h⟩ := elegir ho hu hb 2100
  obtain ⟨A,ha,hA⟩ := datos.interior ho hb h hn
  refine ⟨A,?_,hA⟩
  intro n h'
  obtain ⟨hl,hr,hodd,⟨i,hi,hf,ht⟩,he⟩ := ha n h'
  exact ⟨hl,hr,hodd,⟨i,hi,hf trivial,ht⟩,he⟩

theorem Datos.visitar (datos : Datos) (ho : Odd b) (hu : ¬3 ∣ b) (hb : Piso b)
    (hn : 2^840164*b≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, Meta False b b N n) ∧ N ≤ 2^423509*b*A.card := by
  obtain ⟨u,h⟩ := elegir ho hu le_rfl 0
  apply datos.contar ho le_rfl h (h.techo (K:=0) (by decide))
    (fun hh => hh.elim) _ hn (by decide) (by decide)
  intro x r e _ hv
  obtain ⟨k,hk⟩ := h.paso
  exact hb x hv.camino.pos _ (hk.trans hv.camino).ordinary

#print axioms Datos.contar
#print axioms Datos.umbral_largo
#print axioms hoja_alta
#print axioms Datos.interior
#print axioms Datos.umbral
#print axioms Datos.visitar
end
end Ratón.Tronco
