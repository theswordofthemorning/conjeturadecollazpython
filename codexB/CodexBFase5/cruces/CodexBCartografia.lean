import CodexBBastanDieciocho

/- Codex B · Cartografía identitaria. Cada enlace conserva el desfase
   de altura y el de impares. Al empalmar se puede recortar la cola
   duplicada en la rama central. -/
namespace CodexBCartografia
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBRedConRelevos (Regla)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

abbrev Coordenadas := ℤ × ℤ
def marca (x i : ℕ) : Coordenadas := (i,peso i x)
def anota (x i y j : ℕ) (u : Coordenadas) :=
  iterar i x=iterar j y ∧ marca x i-marca y j=u
def pista (x y : ℕ) (u : Coordenadas) := ∃ i j, anota x i y j u
def enlace (L : Regla) (x y : ℕ) (u : Coordenadas) :=
  viajero x ∧ viajero y ∧ ∃ i j, L x i ∧ L y j ∧ anota x i y j u

inductive Ruta (L : Regla) : ℕ → ℕ → ℕ → Coordenadas → Prop
  | cero (x : ℕ) : Ruta L x x 0 0
  | paso {x y z n : ℕ} {u v : Coordenadas} :
      enlace L x y u → Ruta L y z n v → Ruta L x z (n+1) (u+v)
def mapa (L : Regla) (x y : ℕ) (u : Coordenadas) := ∃ n, Ruta L x y n u
def ventana (D : ℕ) : Regla := fun _ i=>i≤D

variable {L M : Regla} {D x y z i j k l m n : ℕ} {u v : Coordenadas}

theorem suma (x i n : ℕ) :
    marca x (i+n)=marca x i+marca (iterar i x) n := by
  ext <;> simp [marca,Cota.sumaPeso]

theorem inicio (x : ℕ) : marca x 0=0 := by ext <;> simp [marca,peso]

theorem estira (p : anota x i y j u) (m : ℕ) : anota x (i+m) y (j+m) u := by
  refine ⟨continua p.1 m,?_⟩
  rw [suma,suma,p.1,add_sub_add_right_eq_sub,p.2]

theorem inversa (p : anota x i y j u) : anota y j x i (-u) :=
  ⟨p.1.symm,by rw [←p.2,neg_sub]⟩

theorem une (p : anota x i y j u) (q : anota y j z k v) : anota x i z k (u+v) :=
  ⟨p.1.trans q.1,by rw [←p.2,←q.2,sub_add_sub_cancel]⟩

theorem triangula (p : anota x i y j u) (q : anota y k z l v) :
    anota x (i+(k-j)) z (l+(j-k)) (u+v) := by
  have b := estira q (j-k)
  rw [show k+(j-k)=j+(k-j) by omega] at b
  exact une (estira p (k-j)) b

theorem camino (p : enlace L x y u) : Ruta L x y 1 u := by
  simpa only [add_zero] using Ruta.paso p (Ruta.cero y)

theorem gira (p : enlace L x y u) : enlace L y x (-u) := by
  obtain ⟨a,b,i,j,h,g,e⟩ := p
  exact ⟨b,a,j,i,g,h,inversa e⟩

theorem pega (a : Ruta L x y m u) (b : Ruta L y z n v) : Ruta L x z (m+n) (u+v) := by
  induction a with
  | cero => simpa
  | paso p _ h =>
    rw [Nat.succ_add]
    simpa only [@add_assoc Coordenadas _] using Ruta.paso p (h b)

theorem revierte (a : Ruta L x y m u) : Ruta L y x m (-u) := by
  induction a with
  | cero => rw [neg_zero];exact .cero _
  | paso p _ h =>
    rw [neg_add_rev]
    exact pega h (camino (gira p))

theorem relaja (g : ∀ a b, L a b → M a b) (p : Ruta L x y m u) : Ruta M x y m u := by
  induction p with
  | cero => exact .cero _
  | paso e _ h =>
    obtain ⟨p,q,i,j,a,b,t⟩ := e
    exact .paso ⟨p,q,i,j,g _ _ a,g _ _ b,t⟩ h

theorem realiza (p : Ruta L x y m u) : pista x y u := by
  induction p with
  | cero => exact ⟨0,0,rfl,sub_self _⟩
  | paso e _ h =>
    obtain ⟨_,_,_,_,_,_,q⟩ := e
    obtain ⟨_,_,v⟩ := h
    exact ⟨_,_,triangula q v⟩

theorem tope (p : Ruta (ventana D) x y m u) :
    ∃ i≤m*D, ∃ j≤m*D, anota x i y j u := by
  induction p with
  | cero => exact ⟨0,by omega,0,by omega,rfl,sub_self _⟩
  | @paso a b c n f g e _ h =>
    obtain ⟨_,_,i,j,p,q,w⟩ := e
    obtain ⟨k,hk,l,hl,r⟩ := h
    unfold ventana at p q
    rw [Nat.succ_mul]
    exact ⟨_,by omega,_,by omega,triangula w r⟩

theorem circuito (p : Ruta (ventana D) x x m u) (t : 0<u.1) :
    ∃ a d : ℕ, 0<d ∧ a+d≤m*D ∧ iterar d (iterar a x)=iterar a x ∧
      u=marca (iterar a x) d := by
  obtain ⟨i,h,j,_,e,rfl⟩ := tope p
  have v : j < i := by simp only [Prod.fst_sub,marca] at t;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le v.le
  rw [sumar] at e
  exact ⟨j,d,by omega,h,e,by rw [suma,add_sub_cancel_left]⟩

end CodexBCartografia
#print axioms CodexBCartografia.triangula
#print axioms CodexBCartografia.pega
#print axioms CodexBCartografia.realiza
#print axioms CodexBCartografia.circuito
