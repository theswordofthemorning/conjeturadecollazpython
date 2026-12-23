import CodexBPrimerAscenso

/- Codex B · Si la primera cima del mayor es múltiplo de 4,
   la mitad entera sube un paso menos. Los relojes a 1 difieren
   en una fecha, pero el primer descenso del mayor no es posterior. -/
namespace CodexBDosSubidasUnaBajada
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBCartografia (anota estira)
open CodexBPrimerAscenso (Pico Primera Alto sube corta sigues)
open CodexBVisita (paso)
attribute [local irreducible] T iterar peso
variable {x y m c i j n : ℕ}
set_option maxHeartbeats 1600000

structure Par (x m : ℕ) : Prop where
  largo : 6≤m
  unos : 2^m∣x+1
  cima : 4∣iterar m x

theorem pisos (p : Par x m) :
    6≤m ∧ 2<x/2 ∧ 2*(x/2)+1=x ∧ 6*x < iterar m x ∧
    6*(x/2) < iterar (m-1) (x/2) := by
  have u := p.largo
  have l : 2^6∣x+1 := dvd_trans (Nat.pow_dvd_pow 2 u) p.unos
  exact ⟨u,by omega,by omega,CodexBUnicaEnLaCapa.alto (by omega) p.unos,
    CodexBUnicaEnLaCapa.alto (by omega) (CodexBLongitudDelVector.mitad p.unos (by omega))⟩

theorem subidas (p : Par x m) : Pico x m ∧ Pico (x/2) (m-1) := by
  obtain ⟨t,a,b,_,_⟩ := pisos p
  obtain ⟨c,s⟩ := p.unos
  have u : c%2=1 := by
    have g := ImparesSocio.racha s
    have l := p.cima
    have z : (3^m*c)%2=c%2 := by rw [Nat.mul_mod,Nat.pow_mod];simp
    omega
  have r : x/2+1=2^(m-1)*c := by
    rw [show m=m-1+1 by omega,pow_succ',mul_assoc] at s
    omega
  exact ⟨(sube s u (by omega)).1,(sube r u (by omega)).1⟩

theorem juntos (p : Par x m) : anota x (m+2) (x/2) (m+1) (1,0) :=
  CodexBLongitudDelVector.punto p.unos p.cima (by have := p.largo;omega)

theorem cola (p : Par x m) (h : m+1≤n) : anota x (n+1) (x/2) n (1,0) := by
  have e := estira (juntos p) (n-(m+1))
  rwa [show m+2+(n-(m+1))=n+1 by omega,Nat.add_sub_of_le h] at e

theorem antes (p : Par x m) : Alto x (m+2) ∧ Alto (x/2) (m+1) := by
  obtain ⟨u,l,b,c,d⟩ := pisos p
  obtain ⟨v,w⟩ := subidas p
  have g := p.cima
  have f := (juntos p).1
  have h : iterar m x=4*iterar (m+2) x := by
    rw [sumar m 2]
    simp only [iterar,T]
    split_ifs <;> omega
  have j : Alto (x/2) m := by
    have t : x/2 ≤ iterar (m-1+1) (x/2) := by
      rw [paso,T];split <;> omega
    simpa only [Nat.sub_add_cancel (by omega : 1≤m)] using sigues (corta w) t
  have a : x ≤ iterar (m+1) x := by rw [paso,T];split <;> omega
  exact ⟨sigues (sigues (corta v) a) (by change x ≤ iterar (m+2) x;omega),sigues j (by omega)⟩

theorem orden (p : Par x m) (q : Primera (x/2) j) :
    m+2<j ∧ iterar j x<x := by
  have g : m+1<j := by
    by_contra! r
    exact q.2.2.not_ge ((antes p).2 _ q.1 r)
  have a := (cola p (show m+1≤j-1 by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1≤j)] at a
  have h := q.2.2
  rw [show j=j-1+1 by omega,paso,T] at h
  obtain ⟨_,_,b,_,_⟩ := pisos p
  have l : iterar j x<x := by split at h <;> omega
  exact ⟨by by_contra! t;exact l.not_ge ((antes p).1 _ q.1 t),l⟩

theorem primero (p : Par x m) (h : Primera x i) (g : Primera (x/2) j) : i≤j := by
  by_contra! t
  exact (orden p g).2.not_ge (h.2.1 _ g.1 (by omega))

def Uno (x n : ℕ) := iterar n x=1 ∧ ∀ i<n, iterar i x≠1

theorem uno (p : Par x m) (n : ℕ) : Uno x (n+1) ↔ Uno (x/2) n := by
  obtain ⟨_,v,q,_,_⟩ := pisos p
  obtain ⟨g,h⟩ := antes p
  have a (i : ℕ) (l : i≤m+2) : iterar i x≠1 := by
    rcases Nat.eq_zero_or_pos i with rfl|e
    · rw [iterar];omega
    have := g _ e l;omega
  have b (i : ℕ) (l : i≤m+1) : iterar i (x/2)≠1 := by
    rcases Nat.eq_zero_or_pos i with rfl|e
    · rw [iterar];omega
    have := h _ e l;omega
  constructor
  · rintro ⟨f,u⟩
    have l : m+1≤n := by by_contra! t;exact a _ (by omega : n+1≤m+2) f
    refine ⟨(cola p l).1.symm.trans f,?_⟩
    intro i t
    by_cases r : i≤m+1
    · exact b _ r
    rw [←(cola p (by omega : m+1 ≤ i)).1];exact u _ (by omega)
  rintro ⟨f,u⟩
  have l : m+1≤n := by by_contra! t;exact b _ t.le f
  refine ⟨(cola p l).1.trans f,?_⟩
  intro i t
  by_cases r : i≤m+2
  · exact a _ r
  rw [show i = i-1+1 by omega,(cola p (by omega : m+1 ≤ i-1)).1];exact u _ (by omega)

end CodexBDosSubidasUnaBajada
#print axioms CodexBDosSubidasUnaBajada.pisos
#print axioms CodexBDosSubidasUnaBajada.subidas
#print axioms CodexBDosSubidasUnaBajada.juntos
#print axioms CodexBDosSubidasUnaBajada.cola
#print axioms CodexBDosSubidasUnaBajada.antes
#print axioms CodexBDosSubidasUnaBajada.orden
#print axioms CodexBDosSubidasUnaBajada.primero
#print axioms CodexBDosSubidasUnaBajada.uno
