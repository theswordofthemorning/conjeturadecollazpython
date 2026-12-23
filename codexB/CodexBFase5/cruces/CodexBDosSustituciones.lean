import CodexBLosRegresosAD

/- Codex B · R199. Escribimos x=9r−1 en D. Los dos regresos
   ascendentes cambian sólo la parte baja del entero. En ambas
   divisiones el cociente t es el mismo. -/
namespace CodexBDosSustituciones
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee fila)
open CodexBOchoFilas (U largo)
open CodexBRetornoDeLetras (sitio)
open CodexBTechoHastaD (EsD Vuelve a_o_d)
open CodexBLosRegresosAD (dd dad clasifica decide_subida)
open Salidas (T iterar)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y r s d n t : ℕ}
set_option maxHeartbeats 1800000

def indice (x : ℕ) := (x+1)/9
def punto (r : ℕ) := 9*r-1
def Bueno (r : ℕ) := 0<r ∧ r%4≠1
def Regla (r s : ℕ) := (∃ t, r=2*t ∧ s=3*t) ∨ (∃ t, r=8*t+7 ∧ s=9*t+8)
def Sube (r s : ℕ) := r<s ∧ ∃ d, Vuelve (punto r) d ∧ U^[d] (punto r)=punto s

theorem sitio_d (p : Bueno r) : Sitio (punto r) ∧ EsD (punto r) ∧ indice (punto r)=r := by
  unfold Bueno at p
  unfold Sitio EsD indice punto
  rw [lee,ite_eq_right (by omega),ite_eq_left (by omega)]
  exact ⟨by omega,rfl,by omega⟩

theorem origen (p : Sitio x) (h : EsD x) : Bueno (indice x) ∧ punto (indice x)=x := by
  obtain ⟨a,b,c⟩ := a_o_d p h
  unfold Bueno indice punto
  omega

theorem even (p : Bueno (2*t)) : 2*U (punto (2*t))=3*punto (2*t)+1 := by
  have q : punto (2*t)%9=8 ∧ punto (2*t)%2≠0 := by unfold Bueno at p;unfold punto;omega
  have e : largo (punto (2*t))=1 := by
    rw [largo,fila,ite_eq_right (by omega),ite_eq_left q.2];rfl
  rw [U,e,iterar,iterar,T,ite_eq_right q.2]
  omega

theorem triple (t : ℕ) :
    lee (U (punto (8*t+7)))=.A ∧ 8*U (U (punto (8*t+7)))=9*punto (8*t+7)+10 := by
  let x := punto (8*t+7)
  have q : x%9=8 ∧ x%2=0 ∧ x%4≠0 := by unfold x punto;omega
  have e : largo x=2 := by
    rw [largo,fila,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left q.2.2];rfl
  have u : U x=54*t+47 := by
    have w : T x=x/2 := by rw [T,ite_eq_left q.2.1]
    rw [U,e,iterar,iterar,iterar,w,T,ite_eq_right (by omega)]
    unfold x punto
    omega
  change lee (U x)=_ ∧ 8*U (U x)=9*x+10
  rw [u]
  have v : largo (54*t+47)=1 := by
    rw [largo,fila,ite_eq_left (by omega),ite_eq_left (by omega)];rfl
  rw [lee,ite_eq_left (by omega),ite_eq_left (by omega),U,v,iterar,iterar,T,ite_eq_right (by omega)]
  unfold x punto
  exact ⟨rfl,by omega⟩

theorem exacta (p : Bueno r) (q : Bueno s) : Sube r s ↔ Regla r s := by
  obtain ⟨a,b,_⟩ := sitio_d p
  obtain ⟨_,c,_⟩ := sitio_d q
  constructor
  · rintro ⟨l,d,g,u⟩
    have h := clasifica a b g
    rw [u] at h
    unfold Bueno at p q
    unfold punto at h
    rcases h with ⟨_,_,v⟩|⟨_,_,v⟩|⟨_,v⟩
    · exact .inl ⟨r/2,by omega,by omega⟩
    · exact .inr ⟨r/8,by omega,by omega⟩
    omega
  rintro (⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩)
  · have e := even p
    have u : U (punto (2*t))=punto (3*t) := by
      unfold punto at *
      unfold Bueno at p
      omega
    exact ⟨by unfold Bueno at p;omega,1,(dd a b (by rw [u];exact c)).1,u⟩
  obtain ⟨k,v⟩ := triple t
  have u : U (U (punto (8*t+7)))=punto (9*t+8) := by unfold punto at *;omega
  exact ⟨by omega,2,(dad a b k (by rw [u];exact c)).1,u⟩

theorem baja (p : Bueno r) (q : Bueno s) (g : Vuelve (punto r) d)
    (t : U^[d] (punto r)=punto s) (a : ¬Regla r s) : 32*s≤27*r+7 ∧ s<r := by
  obtain ⟨f,h,_⟩ := sitio_d p
  have k : ¬r<s := fun u=>a ((exacta p q).mp ⟨u,d,g,t⟩)
  have j := clasifica f h g
  rw [t] at j
  unfold Bueno at p q
  unfold punto at j
  rcases j with ⟨_,_,v⟩|⟨_,_,v⟩|⟨_,v⟩ <;> omega

end CodexBDosSustituciones
#print axioms CodexBDosSustituciones.sitio_d
#print axioms CodexBDosSustituciones.origen
#print axioms CodexBDosSustituciones.even
#print axioms CodexBDosSustituciones.triple
#print axioms CodexBDosSustituciones.exacta
#print axioms CodexBDosSustituciones.baja
