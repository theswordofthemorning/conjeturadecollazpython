import CodexBTecho27

/- Codex B · Una visita de reloj uniformemente acotado en una
   progresión mixta vence también por precio en el centro. -/
namespace CodexBVisitaUniforme
open Filter Salidas Reinicios CodexBEntorno CodexBPrecioTecho CodexBPrimeraAcotada
open CodexBVisita CodexBFila CodexBSubidaPar CodexBIdentidad
variable {x y j a i h n J K v : ℕ}

theorem uniforme (p : 0<x) (q : Suave a)
    (f : ∀ t, ∃ y, 0<y ∧ y<x+a*t ∧ iterar i y=iterar j (x+a*t)) : Pierde x j := by
  obtain ⟨d,⟨t,rfl⟩,g⟩ := (q.divide.and (necesaria p j (2^i))).exists
  obtain ⟨y,r,l,e⟩ := f t
  exact g ⟨y,i,r,l,e,altura le_rfl l.le⟩

theorem sin_impar (r : iterar i y%3=0) : peso i y=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [CodexBVisita.paso] at r
    have p : iterar i y%2=0 ∧ iterar i y%3=0 := by
      unfold T at r
      split at r <;> omega
    rw [Cota.sumaPeso,ih p.2]
    simp [peso,p.1]

theorem previo (k : x%3=0) : ¬Pierde x 0 := by
  rintro ⟨y,i,_,e,u⟩
  change iterar i y=x at e
  have v := sin_impar (show iterar i y%3=0 by rw [e,k])
  have a := CodexBIdentidad.least (v:=x) (y:=y) ⟨i,e⟩
  rw [CodexBVisita.tres k] at a
  unfold Mejora at u
  rw [v,show peso 0 x=0 from rfl,pow_zero,pow_zero] at u
  have : 0<2^i := by positivity
  omega

def inicio (a J K v : ℕ) := a+2^J*(3^K*v)

theorem eleva (l : h≤J) (u : peso h a=h)
    (f : iterar n y=iterar h a) (w : peso n y=K+h) (v : ℕ) :
    iterar n (y+2^(n+(J-h))*v)=iterar h (inicio a J K v) := by
  have z : inicio a J K v=a+2^h*(3^K*(2^(J-h)*v)) := by
    unfold inicio
    conv => lhs;rw [show J=h+(J-h) by omega,pow_add]
    ring
  rw [z,pow_add,mul_assoc,(alzar n _ _).1,(alzar h _ _).1,u,w,f,pow_add]
  ring

theorem densas (p : Admite a) (u : 0<J) (K : ℕ) :
    ∃ v n, 0<v ∧ n≤4*(K+1) ∧ ∀ j,
      let x := inicio a J K (v+3^(CodexBRamasCaja.espera K)*j)
      ∃ y, 0<y ∧ y<x ∧ iterar (CodexBRamasCaja.espera K+n) y=iterar (CodexBRamasCaja.fecha a) x := by
  obtain ⟨l,h,b⟩ := CodexBRamasCaja.inicial p
  obtain ⟨z,n,c,f,w⟩ := inversa h (K+CodexBRamasCaja.fecha a)
  obtain ⟨v,g,R⟩ := dos_restos 1 0 (z+1) (n+(J-CodexBRamasCaja.fecha a))
    0 (CodexBRamasCaja.espera K)
  refine ⟨v,n,g,by omega,?_⟩
  intro j
  let r := v+3^(CodexBRamasCaja.espera K)*j
  have t : 1 < inicio a J K r := by
    have : 0<2^J*(3^K*r) := by unfold r;positivity
    have := p.1
    unfold inicio
    omega
  have s := (R j).2
  rw [pow_zero,one_mul] at s
  apply empuja t (eleva (by omega) b f w r) l (by omega)
  rw [add_right_comm]
  exact s

end CodexBVisitaUniforme

#print axioms CodexBVisitaUniforme.uniforme
#print axioms CodexBVisitaUniforme.previo
#print axioms CodexBVisitaUniforme.densas
