import CodexBCimaAfin

/- Codex B · Deshacer el incremento de la raíz en cada nodo del árbol.
   La raíz pequeña p puede ser menor que la cota de orden. Por eso no
   se afirma que los centros recuperados conserven el orden original. -/
namespace CodexBProyectar
open Salidas (iterar)
open Reinicios CodexBEntorno CodexBArbolCima CodexBCertificadoLocal
open CodexBTraslado CodexBCopia CodexBProgresionCopia CodexBFlechaAfin CodexBFila
variable {b p H A x y X Y a e i t : ℕ} {f : ℕ → ℕ}

structure Datos (b p H A : ℕ) : Prop where
  pos : 0<p
  plazo : 0<H
  grande : 3^(H+H)<b+1
  corto : Corto b H
  factor : Suave A
  seis : 6∣A
  cima : b+1=p+3^H*A

structure Punto (b p H A X x a : ℕ) : Prop where
  zona : Zona b X
  inicio : X=x+a
  suave : Suave a
  seis : 6∣a
  fecha : ∃ i, i≤H ∧ iterar i X=b+1 ∧ a=paso H i X*A ∧
    ∀ t, iterar i (x+a*t)=p+3^H*(A*t)

def Mueve (b H A t : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ z i, Zona b z → i≤H → iterar i z=b+1 → f z=z+paso H i z*(A*t)

theorem Punto.admite (h : Punto b p H A X x a) : Admite X ↔ Admite x := by
  rw [h.inicio]
  exact CodexBEntornoZona.admite6 _ _ h.seis

theorem Punto.enlace (h : Punto b p H A X x a) (g : Punto b p H A Y y e) :
    Enlaza x y a e := by
  obtain ⟨i,_,_,_,s⟩ := h.fecha
  obtain ⟨j,_,_,_,r⟩ := g.fecha
  exact ⟨i,j,fun t=>(s t).trans (r t).symm⟩

theorem Punto.formula (h : Punto b p H A X x a) (g : Mueve b H A t f) :
    f X=x+a*(t+1) := by
  obtain ⟨i,l,r,q,_⟩ := h.fecha
  rw [g X i h.zona l r,←mul_assoc,←q,h.inicio,Nat.mul_succ]
  omega

theorem posicion (g : Datos b p H A) (u : Llega b i X) (w : iterar i x=p)
    (e : X=x+paso H i x*A) : Punto b p H A X x (paso H i x*A) := by
  have l := (menos g.plazo g.corto u).le
  have m : peso i X=peso i x := by rw [e];exact (sube l _ _).2
  refine ⟨fin u,e,((dos i).prod (tres _)).prod g.factor,dvd_mul_of_dvd_right g.seis _,
    i,l,u.1,by rw [paso,paso,m],?_⟩
  intro t
  rw [mul_assoc,(sube l _ _).1,w]

theorem proyecta (g : Datos b p H A) (q : Zona b X) :
    ∃ x a, Punto b p H A X x a := by
  obtain ⟨i,l,e⟩ := fecha g.plazo g.corto q
  let c := 3^(H-peso i X)*A
  have w : 3^peso i X*c=3^H*A := by
    unfold c
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le ((Cota.tope _ _).trans l.le)]
  obtain ⟨x,_,v,m,y⟩ := CodexBLlegadaAcotada.resta g.pos (e.1.trans g.cima) w
  refine ⟨x,_,posicion g e y ?_⟩
  rw [paso,←m,mul_assoc]
  exact v

theorem copiar (g : Datos b p H A) (t : ℕ) :
    ∃ f, Copia b (b+3^H*(A*t)) f ∧ Mueve b H A t f :=
  levanta g.grande g.plazo g.corto rfl
    (dvd_mul_of_dvd_left (dvd_trans (by decide : 2∣6) g.seis) t)

end CodexBProyectar

#print axioms CodexBProyectar.Punto.enlace
#print axioms CodexBProyectar.Punto.formula
#print axioms CodexBProyectar.posicion
#print axioms CodexBProyectar.proyecta
#print axioms CodexBProyectar.copiar
