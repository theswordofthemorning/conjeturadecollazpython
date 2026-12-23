import CodexBFila

/- Codex B · El punto donde un recorrido entra por primera vez en un ciclo
   puede estar lejos de su mínimo. No se presupone que exista tal punto. -/
namespace CodexBEntrada
open Salidas IgualdadIdentitaria CodexBIdentidad CodexBVisita
variable {z x y b d i : ℕ}

def Periodico (y : ℕ) : Prop := ∃ k, iterar (k+1) y=y
def Repite (x : ℕ) : Prop := ∃ d, Periodico (iterar d x)
def Entra (x y : ℕ) : Prop :=
  Periodico y ∧ ∃ d, iterar d x=y ∧ ∀ i<d, ¬Periodico (iterar i x)

theorem despues (p : Periodico z) (d : ℕ) : Periodico (iterar d z) := by
  obtain ⟨k,e⟩ := p
  exact ⟨k,by rw [←sumar,add_comm,sumar,e]⟩

theorem regresa (p : Periodico z) (d : ℕ) : ∃ i, iterar i (iterar d z)=z := by
  induction d with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨i,e⟩ := ih
    obtain ⟨k,r⟩ := despues p d
    exact ⟨k+i,by rw [CodexBVisita.paso,sumar,←iterar,r,e]⟩

theorem llega (p : Periodico z) (e : Identicos y z) : hits z y := by
  obtain ⟨i,j,g⟩ := (shortcut y z).mp e
  obtain ⟨d,r⟩ := regresa p j
  exact ⟨i+d,by rw [sumar,g,r]⟩

theorem clase (e : Identicos x y) : Repite x ↔ Repite y := by
  have h {a b : ℕ} (g : Identicos a b) (r : Repite a) : Repite b := by
    obtain ⟨i,p⟩ := r
    obtain ⟨d,r⟩ := llega p (identicos_trans (identicos_symm g) (QuinceMenos.adelante i a))
    exact ⟨d,r ▸ p⟩
  exact ⟨h e,h (identicos_symm e)⟩

theorem minimo (p : Periodico z) (hz : 0<z) :
    Raices.Minimo (owner z) := by
  obtain ⟨d,e⟩ := reaches z
  refine ⟨positive hz,fun y _ g=>?_⟩
  apply least
  exact llega p (identicos_trans (identicos_symm g)
    ((shortcut _ _).mpr ⟨d,0,e⟩))

theorem de_minimo (a : Raices.Minimo x) (e : hits y x) : owner y=x := by
  obtain ⟨d,r⟩ := e
  obtain ⟨i,s⟩ := reaches y
  have hy := BasesPadres.positivo d x a.1
  rw [r] at hy
  exact le_antisymm (least ⟨d,r⟩)
    (a.2 _ (positive hy) (QuinceMenos.encuentro (r.trans s.symm)))

theorem cumple (a : Raices.Minimo x) : CodexBFila.Admite x := by
  refine ⟨?_,CodexBFila.no_dos (de_minimo a ⟨0,rfl⟩) a.1⟩
  have e : Identicos x (T x) := QuinceMenos.adelante 1 x
  have p : 0<T x := BasesPadres.positivo 1 _ a.1
  have u := a.2 _ p e
  unfold T at u p
  split_ifs at * <;> omega

theorem otra_cita (e : Repite x) : ∃ y, Entra x y := by
  classical
  unfold Repite at e
  exact ⟨_,Nat.find_spec e,Nat.find e,rfl,fun _ s=>Nat.find_min e s⟩

theorem inyectivo (p : Periodico y) (q : Periodico z) (e : T y=T z) : y=z := by
  obtain ⟨i,f⟩ := p
  obtain ⟨j,g⟩ := q
  have a : iterar i (T z)=y := by rwa [←e,←iterar]
  have b : iterar j (T y)=z := by rwa [e,←iterar]
  have h := congrArg (iterar (j+1)) a
  rw [←sumar,add_comm,sumar,show iterar (j+1) (T z)=T z by
    rw [←iterar,CodexBVisita.paso,g],a,iterar,b] at h
  exact h

theorem anterior (p : Periodico y) : ∃ z, T z=y ∧ Periodico z := by
  obtain ⟨k,e⟩ := p
  rw [CodexBVisita.paso] at e
  exact ⟨_,e,despues ⟨k,by rw [CodexBVisita.paso,e]⟩ k⟩

theorem unica (r : Entra x y) (s : Entra x z) : y=z := by
  obtain ⟨p,i,e,f⟩ := r
  obtain ⟨q,j,a,b⟩ := s
  subst y z
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (b _ h p)
  · rw [h]
  exact False.elim (f _ h q)

theorem en_un_paso (g : hits z x) (h : ¬Periodico z) (a : T z=y)
    (p : Periodico y) : Entra x y := by
  obtain ⟨i,e⟩ := g
  refine ⟨p,i+1,by rw [CodexBVisita.paso,e,a],?_⟩
  intro d k f
  obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le (show d≤i by omega)
  rw [r,sumar] at e
  exact h (e ▸ despues f j)

theorem dos_ramales (u : hits y x) (v : hits z x) (n : y≠z) (e : T y=b) (f : T z=b) :
    Entra x b := by
  have a {c t : ℕ} (r : hits c x) (s : hits t x) (g : c≠t) (l : T c=b) (m : T t=b) :
      Periodico b := by
    obtain ⟨i,h⟩ := r
    obtain ⟨j,k⟩ := s
    have r := congrArg T h
    have s := congrArg T k
    rw [←CodexBVisita.paso,l] at r
    rw [←CodexBVisita.paso,m] at s
    have w {p q : ℕ} (d : p<q) (u : iterar p x=b) (v : iterar q x=b) :
        Periodico b := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le d
      exact ⟨k,by rw [←u,←sumar,show p+(k+1)=q by omega,v,u]⟩
    rcases lt_trichotomy i j with z|z|z
    · exact w (by omega : i+1<j+1) r s
    · subst j
      exact False.elim (g (h.symm.trans k))
    exact w (by omega : j+1<i+1) s r
  have p := a u v n e f
  by_cases h : Periodico y
  · exact en_un_paso v (fun q=>n (inyectivo h q (e.trans f.symm))) f p
  exact en_un_paso u h e p

theorem fuga : ¬Repite x ↔ Function.Injective (fun i=>iterar i x) := by
  constructor
  · intro h i j e
    have a {d k : ℕ} (l : d<k) (r : iterar d x=iterar k x) : False := by
      refine h ⟨d,k-d-1,?_⟩
      rw [←sumar,show d+(k-d-1+1)=k by omega,r]
    rcases lt_trichotomy i j with z|z|z
    · exact False.elim (a z e)
    · exact z
    exact False.elim (a z e.symm)
  rintro h ⟨i,k,g⟩
  rw [←sumar] at g
  have := h g
  omega

end CodexBEntrada

#print axioms CodexBEntrada.clase
#print axioms CodexBEntrada.minimo
#print axioms CodexBEntrada.cumple
#print axioms CodexBEntrada.unica
#print axioms CodexBEntrada.dos_ramales
#print axioms CodexBEntrada.fuga
