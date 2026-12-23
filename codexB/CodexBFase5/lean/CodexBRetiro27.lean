import CodexBBarrera27

/- Codex B · La primera cita a techo entre la cima de la fecha 45
   y 171 veces el origen queda fijada en la fecha 59. -/
namespace CodexBRetiro27
open Salidas CodexBFila CodexBRectas CodexBInversasRectas CodexBBarrera27
open CodexBPrecioTecho CodexBPrimeraAcotada CodexBPrimerExceso CodexBPotencialCaja
variable {x y a b i j k t : ℕ}

theorem amplia (h : Dentro a i y) (w : a≤b) : Dentro b i y :=
  fun d r=>(h d r).trans w

theorem sigue (v : Visita x i b) (w : i≤j) (h : Dentro b j x) : Visita x j b := by
  obtain ⟨y,k,p,u,e,z⟩ := v
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le w
  refine ⟨y,k+m,p,u,by rw [sumar,e,sumar],?_⟩
  intro n l
  by_cases r : n≤k
  · exact z n r
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show k≤n by omega)
  rw [sumar,e,←sumar]
  exact h _ (by omega)

theorem superior (t : ℕ) : valor cumbre t≤171*valor inicio t := by
  rw [←multiplicar]
  exact menor (by decide +kernel) _

theorem ruta (t : ℕ) :
    iterar 45 (valor inicio t)=valor cumbre t ∧
    iterar 58 (valor inicio t)=valor sitio t ∧
    iterar 59 (valor inicio t)=valor salida t ∧
    Dentro (valor cumbre t) 59 (valor inicio t) ∧
    0<valor salida t ∧ valor salida t<valor inicio t := by
  refine ⟨(pasa (b:=cumbre) (by decide +kernel) t).1,
    (pasa (b:=cumbre) (by decide +kernel) t).1,
    (pasa (b:=cumbre) (by decide +kernel) t).1,
    dentro (y:=salida) (by decide +kernel) (by decide +kernel) t,
    by unfold valor;exact Nat.add_pos_left (by decide : 0<salida.base) _,
    estricto (by decide +kernel) t⟩

theorem antes (f : b≤171*valor inicio t) (l : i<59) :
    ¬Visita (valor inicio t) i b := by
  intro v
  have g := ruta t
  have h := amplia g.2.2.2.1 (superior t)
  have u : Visita (valor inicio t) i (171*valor inicio t) := by
    obtain ⟨y,k,p,m,e,z⟩ := v
    exact ⟨y,k,p,m,e,amplia z f⟩
  obtain ⟨y,k,_,m,e,z⟩ := sigue u (show i≤58 by omega) (fun j w=>h j (by omega))
  have q : valor techo t=171*valor inicio t := multiplicar _ _ _
  rw [←q] at z
  exact m.not_ge (CodexBInversasRectas.minimo cubierto (e.trans g.2.1)
    (fun j w=>z j w.le)).1

theorem cita (u : valor cumbre t≤b) : Cita (valor inicio t) 59 b := by
  obtain ⟨_,_,e,s,p,m⟩ := ruta t
  refine ⟨amplia s u,valor salida t,0,p,m,e.symm,?_⟩
  intro j w
  rw [show j=0 by omega,iterar,←e]
  exact (s 59 le_rfl).trans u

theorem primera (l : valor cumbre t≤b) (u : b≤171*valor inicio t) :
    PrimeroBajo (valor inicio t) 59 b :=
  ⟨cita l,fun _ g=>antes u g⟩

theorem pierde (t : ℕ) :
    SaleDeLista (valor (pred cumbre) t) (valor inicio t) := by
  have h := anterior (x:=cumbre) (by decide) t
  have p : Admite (valor inicio t) := CodexBRectas.admite (by decide +kernel) t
  have u : valor inicio t≤valor (pred cumbre) t := menor (by decide +kernel) t
  have q := superior t
  have m := (ruta t).1
  refine ⟨CodexBPermanentePrecio.activo_antes (by have := p.1;omega) u
    (by omega : valor (pred cumbre) t < iterar 45 (valor inicio t))
    (fun _ l=>antes (by omega) (by omega)),?_⟩
  rw [←h]
  exact CodexBPermanentePrecio.inactivo (cita le_rfl)

end CodexBRetiro27

#print axioms CodexBRetiro27.ruta
#print axioms CodexBRetiro27.antes
#print axioms CodexBRetiro27.primera
#print axioms CodexBRetiro27.pierde
