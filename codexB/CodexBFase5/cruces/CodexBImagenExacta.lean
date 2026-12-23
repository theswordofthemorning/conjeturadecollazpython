import CodexBTodosLosResiduos

/- Codex B · La imagen a peso fijo de cada clase es exactamente la
   misma. Las progresiones pueden empezar en un representante cualquiera. -/
namespace CodexBImagenExacta
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTodosLosResiduos (Bloque necesario universal)
open CodexBEncuentroDieciseis (viajero)
open CodexBCualquierProgresion (sub)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a M d N K x z : ℕ}
set_option maxHeartbeats 1200000

def imagen (a M N K : ℕ) :=
    {z | ∃ x, 0<x ∧ x%M=a ∧ peso N x=K ∧ iterar N x=z}
def destinos := {z : ℕ | z%3≠0}

theorem positivo (t : z%3≠0) (u : iterar N x=z) : 0<x := by
  have h (n : ℕ) : iterar n 0=0 := by
    induction n with
    | zero => rw [iterar]
    | succ n ih => rw [iterar,show T 0=0 by decide +kernel,ih]
  by_contra! g
  rw [show x=0 by omega,h] at u
  omega

theorem exacta (g : Bloque M N K) (p : 0<K) (e : a<M) :
    imagen a M N K=destinos := by
  obtain ⟨R,f,_⟩ := g
  ext z
  constructor
  · rintro ⟨x,t,_,v,rfl⟩
    exact necesario t (by rw [v];exact p)
  intro u
  obtain ⟨h,t,v⟩ := f a e z u
  exact ⟨_,positivo u t,h,v,t⟩

theorem iguales (p : 0<M) :
    ∃ K₀, ∀ K≥K₀, ∃ N₀, ∀ N≥N₀, ∀ a<M, imagen a M N K=destinos := by
  obtain ⟨k,h⟩ := universal p
  refine ⟨k+1,?_⟩
  intro K l
  obtain ⟨n,g⟩ := h K (by omega)
  exact ⟨n,fun _ u _ e=>exacta (g _ u) (by omega) e⟩

theorem eleva (e : x%M=a) (g : d∣M) : ∃ n, x=a+d*n := by
  obtain ⟨b,s⟩ := g
  refine ⟨b*(x/M),?_⟩
  rw [←mul_assoc,←s,←e,Nat.mod_add_div]

def Envio (a d N K : ℕ) (X : ℕ → ℕ) :=
    (∀ w, viajero w → X w∈sub a d ∧ viajero (X w) ∧
      iterar N (X w)=T w ∧ peso N (X w)=K) ∧
    (∀ w v, viajero w → viajero v → w<v → X w<X v)

theorem restringe (r : viajero a) (g : Bloque M N K)
    (t : a<M) (s : 589824*d∣M) : ∃ X, Envio a d N K X := by
  obtain ⟨R,f,v⟩ := g
  refine ⟨fun w=>R a (T w),?_,?_⟩
  · intro w p
    have k := (CodexBCopiaSimultanea.impar p).2.2.1
    obtain ⟨h,c,l⟩ := f a t (T w) (by omega)
    obtain ⟨n,y⟩ := eleva h s
    rw [mul_assoc] at y
    refine ⟨⟨n,y⟩,?_,c,l⟩
    change viajero (R a (T w))
    rw [y];unfold viajero;rw [Nat.add_mul_mod_self_left];exact r
  intro w y p q l
  obtain ⟨u,_,j,_⟩ := CodexBCopiaSimultanea.impar p
  obtain ⟨c,_,b,_⟩ := CodexBCopiaSimultanea.impar q
  exact v a t a t _ _ (by omega) (by omega) (by omega)

theorem copias (r : viajero a) (p : 0<d) :
    ∃ K₀, ∀ K≥K₀, ∃ N₀, ∀ N≥N₀, ∃ X, Envio a d N K X := by
  let M := 589824*d*(a+1)
  have u : 0<589824*d := by positivity
  have l : a<M := (Nat.lt_succ_self a).trans_le (Nat.le_mul_of_pos_left _ u)
  obtain ⟨k,h⟩ := universal (show 0<M by omega)
  refine ⟨k,?_⟩
  intro K t
  obtain ⟨n,g⟩ := h K t
  exact ⟨n,fun _ v=>restringe r (g _ v) l (dvd_mul_right _ _)⟩

end CodexBImagenExacta
#print axioms CodexBImagenExacta.positivo
#print axioms CodexBImagenExacta.exacta
#print axioms CodexBImagenExacta.iguales
#print axioms CodexBImagenExacta.eleva
#print axioms CodexBImagenExacta.restringe
#print axioms CodexBImagenExacta.copias
